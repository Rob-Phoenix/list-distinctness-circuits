/-
# Graph-acyclicity circuit bound — formalization of Weis's cor:reductions (3)

Niche paper #2 (Sterling's desk, Track B, Phoenix LLC). Milestone 2 state, Dec 25, 2026.

**What this file is.** A Lean formalization, in CSLib/Complexitylib vocabulary, of the
graph-acyclicity superlinear circuit lower bound that Daniel Weis's note
(`danielweis/list-distinctness-circuits` @ `eea4c995b8693f510be51cb685765864863046fb`)
states as Corollary `cor:reductions`, item (3), in prose only. The bound is proved by
Weis's reduction: a circuit for acyclicity on a specific family of edge lists yields a
circuit for element distinctness at essentially the same size, contradicting the
formalized distinctness bound (`CircuitLowerBound.circuit_lower_bound`).

**Conditionality (verbatim in substance; must appear in the paper).** The bound is a
corollary of OpenAI's Theorem 2.2 (*The matrix multiplication exponent is nine fourths*,
Nov 24, 2026), conditional on that theorem exactly as Weis's main theorem is. Theorem 2.2
is unrefereed. This file formalizes a reduction step; it proves nothing about P vs NP,
separates nothing, and moves P vs NP not at all.

**Verification status.** NOT YET COMPILED. First compilation is the GitHub Actions CI run
prepared in `ci-workflow-draft.yml` (Phoenix dispatches it account-side). Every external
name used below was verified against the pinned sources on Dec 25, 2026 (milestone 2,
step M2.0; see `milestone-2-log.md`): Complexitylib @ `242879e`, CSLib @ `254e30e`,
Mathlib @ `d13f23b`, Weis @ `eea4c99`, openai/math @ `3344da5`, Lean 4.34.1.

**Sorry inventory (every `sorry` is scheduled work, none is hidden):**
- `Circuit.subst_val`, `Circuit.subst_eval` — M3 (substitution lemma proof).
- `label_enc` — M2.1 (decoding of `enc` through the block layout).
- `acyclic_iff_nodup`, `graphAcyclicity_enc` — M4 (combinatorial core + glue).
- The four headline theorems — M5 (glue, plan §6 steps 1–4).
Until those land, `#print axioms` at the end of this file will report `sorryAx` for the
affected theorems; the release gate (M5) requires exactly
{`propext`, `Classical.choice`, `Quot.sound`} and a `leanchecker --fresh` replay.
-/

import CircuitLowerBound
import Mathlib.Combinatorics.SimpleGraph.Acyclic

open Cslib.Circuits (Wire Line Program Signature Interpretation single fullSignature
  fullInterpretation complexity)
open Cslib.Circuits.Boolean (elementDistinctness)

/-! ## The acyclicity function (plan §2, with the M2.0-verified Mathlib name)

M2.0 finding: at the pinned Mathlib rev `d13f23b` the acyclicity predicate is
`SimpleGraph.IsAcyclic` (`def IsAcyclic : Prop := ∀ ⦃v⦄ (c : G.Walk v v), ¬ c.IsCycle`,
Mathlib/Combinatorics/SimpleGraph/Acyclic.lean) — there is no `SimpleGraph.Acyclic`.
The plan's R2 fallback (a) applies: the name is substituted here, behind
`graphAcyclicity`'s `decide (…)`, exactly as the plan's isolation design intended.
Complexitylib @ `242879e` was checked (full repo tree scan + targeted greps) and does
NOT define a graph-acyclicity Boolean function, so the function is defined here.

Note: `SimpleGraph.IsAcyclic` has no `Decidable` instance at the pin (it quantifies
over all walks), so `decide` resolves through the low-priority classical instance and
`graphAcyclicity` is `noncomputable`. It is still a perfectly definite Bool-valued
function, which is all the circuit statements quantify over. Consequence for the
plan's M2.0(d) sanity checks: kernel-`decide` evaluation is available for the
*distinctness* side and for the (computable) label layer, but not for
`graphAcyclicity` itself; the two w = 1 acyclicity instances are instead discharged
in M4 through `acyclic_iff_nodup`. -/

namespace AcyclicityBound

/-- The two `b`-bit vertex labels carried by edge `e` of an edge list `y`, decoded
through Complexitylib's block layout: block `e` of `y` (via `Cslib.BitString.block`)
is `2 * b` bits; endpoint `s = 0` takes its first `b` bits, `s = 1` its last `b` bits.
Mirrors the decoding pattern of `CircuitLowerBound.computes_of_ed`. -/
def label (E b : ℕ) (y : Fin (E * (2 * b)) → Bool) (e : Fin E) (s : Fin 2) :
    Fin b → Bool :=
  fun j => Cslib.BitString.block y e ⟨s.val * b + j.val, by
    have hs := s.isLt
    have hj := j.isLt
    have hs1 : s.val ≤ 1 := by omega
    have hsb : s.val * b ≤ b := by
      have hs01 : s.val = 0 ∨ s.val = 1 := by omega
      rcases hs01 with h0 | h1
      · simp [h0]
      · simp [h1]
    omega⟩

/-- The graph on `b`-bit labels whose edges are the `E` pairs decoded from `y`.
Vertex type is the label type itself. -/
def edgeGraph (E b : ℕ) (y : Fin (E * (2 * b)) → Bool) : SimpleGraph (Fin b → Bool) :=
  SimpleGraph.fromRel (fun u v => ∃ e : Fin E, label E b y e 0 = u ∧ label E b y e 1 = v)

/-- The acyclicity function on edge lists, as a plain Boolean function on bit strings,
in the style of Complexitylib's `elementDistinctness`. -/
noncomputable def graphAcyclicity (E b : ℕ) (y : Fin (E * (2 * b)) → Bool) : Bool :=
  @decide (edgeGraph E b y).IsAcyclic (Classical.propDecidable _)

/-! ## The label layer (plan §4)

Labels are functions `Fin (2 * w + 1) → Bool`; bit `p` means bit `p.val`.
- `rootLabel` is constantly `false`.
- `aLabel i`: bit `w` is `true` (the tag separating the `a` family from `r`);
  bits below `w` are the bits of `i`; all other bits are `false`.
- `bLabel y`: bit `2 * w` is `true` (the tag separating the `b` family);
  bits below `2 * w` are exactly `y`. -/

/-- The root label: all zeros. -/
def rootLabel (w : ℕ) : Fin (2 * w + 1) → Bool := fun _ => false

/-- The label of `a_i`: tag bit `w` set, low `w` bits are the bits of `i`. -/
def aLabel (w : ℕ) (i : Fin (2 ^ w)) : Fin (2 * w + 1) → Bool :=
  fun p => if h : (p : ℕ) = w then true
    else if (p : ℕ) < w then Nat.testBit i.val p.val else false

/-- The label of `b_y`: tag bit `2 * w` set, low `2 * w` bits are exactly `y`. -/
def bLabel (w : ℕ) (y : Fin (2 * w) → Bool) : Fin (2 * w + 1) → Bool :=
  fun p => if h : (p : ℕ) = 2 * w then true else y ⟨p.val, by
    have hp := p.isLt
    omega⟩

theorem rootLabel_apply (w : ℕ) (p : Fin (2 * w + 1)) : rootLabel w p = false := rfl

theorem aLabel_of_val_eq_w (i : Fin (2 ^ w)) {p : Fin (2 * w + 1)} (hp : (p : ℕ) = w) :
    aLabel w i p = true := by
  unfold aLabel
  rw [dif_pos hp]

theorem bLabel_of_val_eq (y : Fin (2 * w) → Bool) {p : Fin (2 * w + 1)}
    (hp : (p : ℕ) = 2 * w) : bLabel w y p = true := by
  unfold bLabel
  rw [dif_pos hp]

theorem aLabel_of_val_eq_two_mul (hw : 0 < w) (i : Fin (2 ^ w)) {p : Fin (2 * w + 1)}
    (hp : (p : ℕ) = 2 * w) : aLabel w i p = false := by
  unfold aLabel
  rw [dif_neg (by omega), if_neg (by omega)]

theorem bLabel_apply_of_lt (y : Fin (2 * w) → Bool) {p : Fin (2 * w + 1)}
    (hp : (p : ℕ) < 2 * w) : bLabel w y p = y ⟨p.val, hp⟩ := by
  unfold bLabel
  rw [dif_neg (show ¬ (p : ℕ) = 2 * w by omega)]

theorem aLabel_apply_of_lt (i : Fin (2 ^ w)) {p : Fin (2 * w + 1)} (hp : (p : ℕ) < w) :
    aLabel w i p = Nat.testBit i.val p.val := by
  unfold aLabel
  rw [dif_neg (by omega), if_pos hp]

/-- The `b` labels are pairwise distinct for distinct `y` (plan §4 table). -/
theorem bLabel_injective (w : ℕ) : Function.Injective (bLabel w) := by
  intro y z h
  funext p
  have h2 := congrFun h ⟨p.val, by have := p.isLt; omega⟩
  rw [bLabel_apply_of_lt y p.isLt, bLabel_apply_of_lt z p.isLt] at h2
  exact h2

/-- The `a` labels are pairwise distinct for distinct `i` (plan §4 table):
bits below `w` recover `i`, and bits at or above `w` of `i.val < 2 ^ w` vanish. -/
theorem aLabel_injective (w : ℕ) : Function.Injective (aLabel w) := by
  intro i j h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < w
  · have h2 := congrFun h ⟨b, by omega⟩
    rw [aLabel_apply_of_lt i hb, aLabel_apply_of_lt j hb] at h2
    exact h2
  · have hi : i.val < 2 ^ b :=
      lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by decide) (by omega))
    have hj : j.val < 2 ^ b :=
      lt_of_lt_of_le j.isLt (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_eq_false_of_lt hi, Nat.testBit_eq_false_of_lt hj]

/-- Disjointness of the three label families (plan §4), via single distinguishing bits. -/
theorem rootLabel_ne_aLabel (hw : 0 < w) (i : Fin (2 ^ w)) : rootLabel w ≠ aLabel w i := by
  intro h
  have h2 := congrFun h ⟨w, by omega⟩
  rw [rootLabel_apply, aLabel_of_val_eq_w i rfl] at h2
  exact Bool.false_ne_true h2

theorem rootLabel_ne_bLabel (hw : 0 < w) (y : Fin (2 * w) → Bool) :
    rootLabel w ≠ bLabel w y := by
  intro h
  have h2 := congrFun h ⟨2 * w, by omega⟩
  rw [rootLabel_apply, bLabel_of_val_eq y rfl] at h2
  exact Bool.false_ne_true h2

theorem aLabel_ne_bLabel (hw : 0 < w) (i : Fin (2 ^ w)) (y : Fin (2 * w) → Bool) :
    aLabel w i ≠ bLabel w y := by
  intro h
  have h2 := congrFun h ⟨2 * w, by omega⟩
  rw [aLabel_of_val_eq_two_mul hw i rfl, bLabel_of_val_eq y rfl] at h2
  exact Bool.false_ne_true h2

/-! ## The encoding and the projection property (plan §4)

`sigma w` is the substitution index map of plan §5 specialized to the reduction:
every edge-list position is either a constant (`.inl`) — every bit of an `r` or `a_i`
label, and the tag bit `2 * w` of a `b` label — or exactly one input bit (`.inr`) —
bit `p < 2 * w` of a `b_{x_i}` label is bit `p` of the word `x_i`, i.e. input position
`finProdFinEquiv (i, ⟨p, ·⟩)` in the `layout w` layout. `enc w` applies the map. -/

/-- The halved edge index: edge `e` of the hard family belongs to word `e / 2`. -/
def halfIdx {w : ℕ} (e : Fin (2 ^ (w + 1))) : Fin (2 ^ w) :=
  ⟨e.val / 2, by
    have hpow : (2 : ℕ) ^ (w + 1) = 2 ^ w * 2 := pow_succ 2 w
    have he : e.val < 2 * 2 ^ w := by
      have h1 := e.isLt
      omega
    exact Nat.div_lt_of_lt_mul he⟩
/-- The substitution map for the reduction (plan §4/§5). Decodes the position through
the block layout (`finProdFinEquiv`): edge index `e`, within-block position `q`;
side `s = q / (2 * w + 1)`, label-bit position `p = q % (2 * w + 1)`. -/
def sigma (w : ℕ) : Fin (2 ^ (w + 1) * (2 * (2 * w + 1))) → Bool ⊕ Fin (2 ^ w * (2 * w)) :=
  fun j =>
    let e := (finProdFinEquiv.symm j).1
    let q := (finProdFinEquiv.symm j).2
    let s : ℕ := q.val / (2 * w + 1)
    let p : Fin (2 * w + 1) := ⟨q.val % (2 * w + 1), Nat.mod_lt _ (by omega)⟩
    if e.val % 2 = 0 then
      -- Edge `{r, a_i}`: both labels are constants.
      .inl (if s = 0 then rootLabel w p else aLabel w (halfIdx e) p)
    else if s = 0 then
      -- Edge `{a_i, b_{x_i}}`, first endpoint `a_i`: constant.
      .inl (aLabel w (halfIdx e) p)
    else if hp : (p : ℕ) = 2 * w then
      -- Tag bit of the `b` label: constant `true`.
      .inl true
    else
      -- Low bit of the `b` label: exactly one input bit.
      .inr (finProdFinEquiv (halfIdx e, ⟨p.val, by have := p.isLt; omega⟩))

/-- The hard-family edge list built from a distinctness input `y`. -/
def enc (w : ℕ) (y : Fin (2 ^ w * (2 * w)) → Bool) :
    Fin (2 ^ (w + 1) * (2 * (2 * w + 1))) → Bool :=
  fun j => Sum.elim id y (sigma w j)

/-- The two endpoint labels of edge `e` in the hard family, for the word assignment `x`. -/
def edgePair (w : ℕ) (x : Fin (2 ^ w) → (Fin (2 * w) → Bool)) (e : Fin (2 ^ (w + 1)))
    (s : Fin 2) : Fin (2 * w + 1) → Bool :=
  if e.val % 2 = 0 then (if s = 0 then rootLabel w else aLabel w (halfIdx e))
  else (if s = 0 then aLabel w (halfIdx e) else bLabel w (x (halfIdx e)))

/-- **Decoding lemma (M2.1).** The labels decoded from `enc w y` are exactly the
constructed labels of `edgePair`. Proof obligation: unfold `label`/`Cslib.BitString.block`
and `sigma`, and chase `finProdFinEquiv` arithmetic (side/bit split of `q`, parity of `e`). -/
theorem label_enc (w : ℕ) (y : Fin (2 ^ w * (2 * w)) → Bool) (e : Fin (2 ^ (w + 1)))
    (s : Fin 2) :
    label (2 ^ (w + 1)) (2 * w + 1) (enc w y) e s =
      edgePair w (fun i => Cslib.BitString.block y i) e s := by
  have hblock : ∀ (m k : ℕ) (z : Fin (m * k) → Bool) (i : Fin m) (j : Fin k),
      Cslib.BitString.block z i j = z (finProdFinEquiv (i, j)) := by
    intro m k z i j
    rfl -- GAP G1: see header.
  funext p
  have hslt : s.val < 2 := s.isLt
  have hplt : p.val < 2 * w + 1 := p.isLt
  have hqbd : s.val * (2 * w + 1) + p.val < 2 * (2 * w + 1) := by
    have h1 : s.val * (2 * w + 1) ≤ 1 * (2 * w + 1) :=
      Nat.mul_le_mul (by omega) (le_refl _)
    omega
  have hdiv : (s.val * (2 * w + 1) + p.val) / (2 * w + 1) = s.val := by
    have h1 : s.val * (2 * w + 1) + p.val = p.val + (2 * w + 1) * s.val := by ring
    rw [h1, Nat.add_mul_div_left _ _ (show 0 < 2 * w + 1 by omega),
      Nat.div_eq_of_lt hplt, zero_add]
  have hmod : (s.val * (2 * w + 1) + p.val) % (2 * w + 1) = p.val := by
    have h1 : s.val * (2 * w + 1) + p.val = p.val + (2 * w + 1) * s.val := by ring
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hplt]
  have hp' : (⟨(s.val * (2 * w + 1) + p.val) % (2 * w + 1),
      Nat.mod_lt _ (show 0 < 2 * w + 1 by omega)⟩ : Fin (2 * w + 1)) = p :=
    Fin.ext hmod
  -- `sigma` at the position `finProdFinEquiv (e, ⟨s.val * (2*w+1) + p.val, _⟩)`
  -- decodes to edge `e`, side `s.val`, bit `p` (via `hdiv` / `hmod` / `hp'`).
  have hsig : sigma w (finProdFinEquiv (e, ⟨s.val * (2 * w + 1) + p.val, hqbd⟩)) =
      if e.val % 2 = 0 then
        .inl (if s.val = 0 then rootLabel w p else aLabel w (halfIdx e) p)
      else if s.val = 0 then
        .inl (aLabel w (halfIdx e) p)
      else if hp : (p : ℕ) = 2 * w then .inl true
      else .inr (finProdFinEquiv (halfIdx e, ⟨p.val, by omega⟩)) := by
    simp only [sigma, Equiv.symm_apply_apply, hdiv, hmod]
  show Cslib.BitString.block (enc w y) e ⟨s.val * (2 * w + 1) + p.val, hqbd⟩ =
    edgePair w (fun i => Cslib.BitString.block y i) e s p
  rw [hblock]
  show Sum.elim id y (sigma w (finProdFinEquiv (e, ⟨s.val * (2 * w + 1) + p.val, hqbd⟩))) =
    edgePair w (fun i => Cslib.BitString.block y i) e s p
  rw [hsig]
  unfold edgePair
  dsimp only
  by_cases he : e.val % 2 = 0
  · simp only [if_pos he]
    rcases (show s.val = 0 ∨ s.val = 1 by omega) with hs | hs
    · have hs0 : s = 0 := Fin.ext hs
      simp only [if_pos hs, if_pos hs0]
      rfl
    · have hsne : s ≠ 0 := by
        intro hcon
        have h2 := congrArg Fin.val hcon
        rw [hs] at h2
        exact one_ne_zero h2
      simp only [if_neg (show ¬ s.val = 0 by omega), if_neg hsne]
      rfl
  · simp only [if_neg he]
    rcases (show s.val = 0 ∨ s.val = 1 by omega) with hs | hs
    · have hs0 : s = 0 := Fin.ext hs
      simp only [if_pos hs, if_pos hs0]
      rfl
    · have hsne : s ≠ 0 := by
        intro hcon
        have h2 := congrArg Fin.val hcon
        rw [hs] at h2
        exact one_ne_zero h2
      simp only [if_neg (show ¬ s.val = 0 by omega), if_neg hsne]
      by_cases hp : (p : ℕ) = 2 * w
      · simp only [dif_pos hp]
        show (true : Bool) = bLabel w (Cslib.BitString.block y (halfIdx e)) p
        exact (bLabel_of_val_eq _ hp).symm
      · have hplt2 : p.val < 2 * w := by omega
        simp only [dif_neg hp]
        show y (finProdFinEquiv (halfIdx e, ⟨p.val, by omega⟩)) =
          bLabel w (Cslib.BitString.block y (halfIdx e)) p
        rw [bLabel_apply_of_lt _ hplt2, hblock]

/-! ## The combinatorial core (plan §6) — statements; proofs are M4. -/

/-- Endpoint labels of edge `e`, computed from `label_enc` + `edgePair` unfolding.
    `s = 0` / `s = 1` cases of `edgePair`. -/
theorem label_enc_zero (w : ℕ) (y : Fin (2 ^ w * (2 * w)) → Bool)
    (e : Fin (2 ^ (w + 1))) :
    label (2 ^ (w + 1)) (2 * w + 1) (enc w y) e 0 =
      if e.val % 2 = 0 then rootLabel w else aLabel w (halfIdx e) := by
  rw [label_enc]
  unfold edgePair
  by_cases he : e.val % 2 = 0 <;> simp [he]
    -- ⚠ the `if s = 0` inside `edgePair` at `s = (0 : Fin 2)` must reduce by
    -- `if_pos rfl`; if `simp` does not close it, use `split_ifs` + `Fin.ext` facts.

theorem label_enc_one (w : ℕ) (y : Fin (2 ^ w * (2 * w)) → Bool)
    (e : Fin (2 ^ (w + 1))) :
    label (2 ^ (w + 1)) (2 * w + 1) (enc w y) e 1 =
      if e.val % 2 = 0 then aLabel w (halfIdx e)
        else bLabel w (Cslib.BitString.block y (halfIdx e)) := by
  rw [label_enc]
  unfold edgePair
  by_cases he : e.val % 2 = 0 <;> simp [he]
    -- ⚠ `if (1 : Fin 2) = 0` needs `if_neg (by decide)`-style discharge.
  

/-- Edges `2 * i` and `2 * i + 1` realize the two pairs for word `i`,
    with the right `halfIdx`. -/
theorem halfIdx_two_mul (w : ℕ) (i : Fin (2 ^ w)) :
    halfIdx ⟨2 * i.val, by
      have hi := i.isLt
      have : (2 : ℕ) ^ (w + 1) = 2 ^ w * 2 := pow_succ 2 w
      omega⟩ = i := by
  unfold halfIdx
  apply Fin.ext
  show (2 * i.val) / 2 = i.val
  omega
  -- Route (a) fix (c): `unfold halfIdx` first, so the goal is the anonymous
  -- constructor and the `show` only needs the projection reduction
  -- `Fin.val ⟨x, _⟩ = x`. The arithmetic closes by `omega` instead of
  -- `Nat.mul_div_cancel_left`, whose exact signature is one less thing to
  -- depend on.

theorem halfIdx_two_mul_add_one (w : ℕ) (i : Fin (2 ^ w)) :
    halfIdx ⟨2 * i.val + 1, by
      have hi := i.isLt
      have : (2 : ℕ) ^ (w + 1) = 2 ^ w * 2 := pow_succ 2 w
      omega⟩ = i := by
  unfold halfIdx
  apply Fin.ext
  show (2 * i.val + 1) / 2 = i.val
  omega

/-- **Edge characterization.** Adjacency in the hard-family graph is exactly:
    a root–`a` pair or an `a`–`b` pair, in either orientation. `w`-uniform. -/
theorem edgeGraph_adj (w : ℕ) (y : Fin (2 ^ w * (2 * w)) → Bool)
    (u v : Fin (2 * w + 1) → Bool) :
    (edgeGraph (2 ^ (w + 1)) (2 * w + 1) (enc w y)).Adj u v ↔
      u ≠ v ∧
        ((∃ i, (u = rootLabel w ∧ v = aLabel w i) ∨
               (u = aLabel w i ∧ v = rootLabel w)) ∨
         (∃ i, (u = aLabel w i ∧ v = bLabel w (Cslib.BitString.block y i)) ∨
               (u = bLabel w (Cslib.BitString.block y i) ∧ v = aLabel w i))) := by
  constructor
  · intro h
    rw [edgeGraph, SimpleGraph.fromRel_adj] at h
    obtain ⟨huv, hrel⟩ := h
    refine ⟨huv, ?_⟩
    rcases hrel with ⟨e, h0, h1⟩ | ⟨e, h0, h1⟩
    · -- R u v : label e 0 = u, label e 1 = v
      rw [label_enc_zero] at h0
      rw [label_enc_one] at h1
      by_cases he : e.val % 2 = 0
      · rw [if_pos he] at h0
        rw [if_pos he] at h1
        exact Or.inl ⟨halfIdx e, Or.inl ⟨h0.symm, h1.symm⟩⟩
      · rw [if_neg he] at h0
        rw [if_neg he] at h1
        exact Or.inr ⟨halfIdx e, Or.inl ⟨h0.symm, h1.symm⟩⟩
    · -- R v u : label e 0 = v, label e 1 = u
      rw [label_enc_zero] at h0
      rw [label_enc_one] at h1
      by_cases he : e.val % 2 = 0
      · rw [if_pos he] at h0
        rw [if_pos he] at h1
        exact Or.inl ⟨halfIdx e, Or.inr ⟨h1.symm, h0.symm⟩⟩
      · rw [if_neg he] at h0
        rw [if_neg he] at h1
        exact Or.inr ⟨halfIdx e, Or.inr ⟨h1.symm, h0.symm⟩⟩
    -- Route (a) fix (forward): the staged `rw [label_enc_zero, label_enc_one]
    -- at h0 h1` cannot work — `label_enc_zero`'s pattern `label … e 0` does not
    -- occur in `h1` (`label … e 1 = v` / `= u`), and `rw … at h0 h1` fails if
    -- any rule misses in any location (the run-16 384/391 errors). The
    -- `if_pos`/`if_neg` rewrites are split per hypothesis for the same reason:
    -- `if_pos he`'s branch metavariables instantiate differently in `h0` and
    -- `h1`, so one combined call would hunt for `h0`'s branch shape in `h1`.
  · rintro ⟨huv, (⟨i, hpair⟩ | ⟨i, hpair⟩)⟩
    · -- root–a pair: realized by edge `2 * i`
      rw [edgeGraph, SimpleGraph.fromRel_adj]
      refine ⟨huv, ?_⟩
      set e : Fin (2 ^ (w + 1)) := ⟨2 * i.val, by
        have hi := i.isLt
        have : (2 : ℕ) ^ (w + 1) = 2 ^ w * 2 := pow_succ 2 w
        omega⟩ with he_def
      have h0 := label_enc_zero w y e
      have h1 := label_enc_one w y e
      have hpar : e.val % 2 = 0 := by
        show (2 * i.val) % 2 = 0
        omega
      have hhalf : halfIdx e = i := halfIdx_two_mul w i
      rw [if_pos hpar] at h0
      rw [if_pos hpar] at h1
      rw [hhalf] at h1
      rcases hpair with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact Or.inl ⟨e, by rw [h0, h1]; exact ⟨hu.symm, hv.symm⟩⟩
      · exact Or.inr ⟨e, by rw [h0, h1]; exact ⟨hv.symm, hu.symm⟩⟩
      -- Route (a) fix (d): the edge is hoisted ONCE via `set`, per the draft's
      -- engineering note, so `h0`, `h1`, `hpar` and the `∃`-witness are the
      -- SAME term `e` (the staged code repeated the anonymous-constructor
      -- term — with its tactic proof — six times, and `rw` matching across
      -- those copies is exactly what is fragile). `hhalf` is obtained by
      -- defeq ascription from `halfIdx_two_mul` (proof irrelevance + the
      -- `set` let-value), NOT by rewriting with it: after `if_pos`, `h0`'s
      -- RHS is `rootLabel w`, which contains no `halfIdx` at all, so the
      -- staged `rw […, halfIdx_two_mul] at h0 h1` must fail in `h0` (the
      -- run-16 414 error). `hhalf` is therefore rewritten in `h1` only.
    · -- a–b pair: realized by edge `2 * i + 1`
      rw [edgeGraph, SimpleGraph.fromRel_adj]
      refine ⟨huv, ?_⟩
      set e : Fin (2 ^ (w + 1)) := ⟨2 * i.val + 1, by
        have hi := i.isLt
        have : (2 : ℕ) ^ (w + 1) = 2 ^ w * 2 := pow_succ 2 w
        omega⟩ with he_def
      have h0 := label_enc_zero w y e
      have h1 := label_enc_one w y e
      have hpar : e.val % 2 ≠ 0 := by
        show (2 * i.val + 1) % 2 ≠ 0
        omega
      have hhalf : halfIdx e = i := halfIdx_two_mul_add_one w i
      rw [if_neg hpar] at h0
      rw [if_neg hpar] at h1
      rw [hhalf] at h0
      rw [hhalf] at h1
      rcases hpair with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact Or.inl ⟨e, by rw [h0, h1]; exact ⟨hu.symm, hv.symm⟩⟩
      · exact Or.inr ⟨e, by rw [h0, h1]; exact ⟨hv.symm, hu.symm⟩⟩
      -- Route (a) fix (d), second branch: same hoisting. Here BOTH `h0`
      -- (`aLabel w (halfIdx e)`) and `h1` (`bLabel w (block y (halfIdx e))`)
      -- contain `halfIdx e` after `if_neg`, so `hhalf` is rewritten in both.

private theorem sym2_ne_of_fst_ne {α : Type*} {x y u v : α} (hxu : x ≠ u) (hxv : x ≠ v) :
    s(x, y) ≠ s(u, v) := by
  intro h
  rw [Sym2.eq, Sym2.rel_iff] at h
  rcases h with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact hxu h1
  · exact hxv h1

/-- An unordered pair differs from another as soon as its SECOND endpoint
differs from both endpoints of the other. -/
private theorem sym2_ne_of_snd_ne {α : Type*} {x y u v : α} (hyu : y ≠ u) (hyv : y ≠ v) :
    s(x, y) ≠ s(u, v) := by
  intro h
  rw [Sym2.eq, Sym2.rel_iff] at h
  rcases h with ⟨-, h2⟩ | ⟨-, h2⟩
  · exact hyv h2
  · exact hyu h2

/-- **Walk lift to an induced subgraph (transfer, part 1).** Any walk in `G`
whose start vertex lies in `s` lifts to a walk in `G.induce s` with the same
support and the same edges, provided `s` contains both endpoints of every
`G`-edge. Proved by induction on the walk; no Mathlib induce/walk API beyond
`induce_adj` (an `Iff.rfl` at the pin era) is used. -/
private theorem walk_lift_to_induce {V : Type*} {G : SimpleGraph V} {s : Set V}
    (hs : ∀ ⦃u v : V⦄, G.Adj u v → u ∈ s ∧ v ∈ s) :
    ∀ ⦃u v : V⦄ (p : G.Walk u v) (hu : u ∈ s),
      ∃ (hv : v ∈ s) (p' : (G.induce s).Walk ⟨u, hu⟩ ⟨v, hv⟩),
        p'.support.map Subtype.val = p.support ∧
        p'.edges.map (Sym2.map Subtype.val) = p.edges := by
  have hmk : ∀ a b : s, Sym2.map Subtype.val s(a, b) = s(a.val, b.val) :=
    fun a b => rfl -- ⚠ definitional (item 14 of the header); fallback `Sym2.map_mk`.
  intro u v p
  induction p with
  | nil =>
    intro hu
    exact ⟨hu, SimpleGraph.Walk.nil, by simp, by simp⟩
  | cons hadj p ih =>
    intro hu
    obtain ⟨-, hw⟩ := hs hadj
    obtain ⟨hv, p', hsupp, hedges⟩ := ih hw
    refine ⟨hv, SimpleGraph.Walk.cons (SimpleGraph.induce_adj.mpr hadj) p', ?_, ?_⟩
    · simp only [SimpleGraph.Walk.support_cons, List.map_cons, hsupp]
    · simp only [SimpleGraph.Walk.edges_cons, List.map_cons, hmk, hedges]

/-- **Transfer (part 2).** If every `G`-edge has both endpoints in `s` and the
induced subgraph on `s` is acyclic, then `G` is acyclic: a `G`-cycle starts at
an endpoint of its first edge, hence in `s`, lifts to the induced subgraph by
`walk_lift_to_induce`, and `IsCycle` transports along the lift because it is
defined from `edges`, `support` and `IsTrail`, all preserved by the lift. -/
private theorem isAcyclic_of_isAcyclic_induce {V : Type*} {G : SimpleGraph V} {s : Set V}
    (hs : ∀ ⦃u v : V⦄, G.Adj u v → u ∈ s ∧ v ∈ s)
    (h : (G.induce s).IsAcyclic) : G.IsAcyclic := by
  intro v c hc
  have hlen : 3 ≤ c.length := hc.three_le_length
  cases c with
  | nil =>
    rw [SimpleGraph.Walk.length_nil] at hlen
    omega
  | cons hadj c' =>
    obtain ⟨hv, -⟩ := hs hadj
    -- NOTE (run-20 fix): the first component of the lift's `∃` is named
    -- `hv'`, not cleared with `-`: the lifted walk's type depends on it
    -- (`Walk ⟨v, hv⟩ ⟨v, hv'⟩`), and clearing it took the dependent names
    -- (`c''`, `hsupp`, `hedges`) down with it in run 20 (unknown-identifier
    -- errors at every use site, none at the `obtain` itself).
    obtain ⟨hv', cyc, hsupp, hedges⟩ :=
      walk_lift_to_induce hs (SimpleGraph.Walk.cons hadj c') hv
    refine h cyc ?_
    rw [SimpleGraph.Walk.isCycle_def] at hc ⊢
    obtain ⟨htrail, hne, htail⟩ := hc
    refine ⟨?_, ?_, ?_⟩
    · -- IsTrail transports: the lifted edges map onto the original edges.
      constructor
      have hnd : (cyc.edges.map (Sym2.map Subtype.val)).Nodup := by
        rw [hedges]
        exact htrail.edges_nodup
      -- Run-21 fix: at the pin `List.Nodup.of_map` takes the map function as
      -- an explicit first argument (`(f : α → β) → Nodup (map f l) → Nodup l`,
      -- Mathlib/Data/List/Nodup.lean:187), so `of_map hnd` supplied `hnd`
      -- where a function was expected.
      exact List.Nodup.of_map (Sym2.map Subtype.val) hnd
    · -- The lift of a walk of length ≥ 3 is not `nil`.
      intro hnil
      apply hne
      have h1 : (SimpleGraph.Walk.cons hadj c').edges.length = 0 := by
        rw [← hedges, hnil]
        simp [SimpleGraph.Walk.edges_nil]
      have h2 : (SimpleGraph.Walk.cons hadj c').edges.length
          = (SimpleGraph.Walk.cons hadj c').length :=
        SimpleGraph.Walk.length_edges _
      omega
    · -- `support.tail` Nodup transports along `Subtype.val`.
      have htail' : cyc.support.tail.map Subtype.val
          = (SimpleGraph.Walk.cons hadj c').support.tail := by
        have h2 := congrArg List.tail hsupp
        -- Run-21 fix: at the pin the core lemma is `List.map_tail :
        -- map f l.tail = (map f l).tail` (Init/Data/List/Lemmas.lean), so
        -- the bridge across `h2`'s `(map f l).tail` is the REVERSED
        -- rewrite; the forward rewrite's pattern `map ?f (tail ?l)` is
        -- absent from `h2`. (No `List.tail_map` for lists exists at the pin.)
        rwa [← List.map_tail] at h2
      exact List.Nodup.of_map Subtype.val (by rw [htail']; exact htail)

/-- **Case `w = 0`.** The right side is automatic (`Fin 1` is a Subsingleton).
For the left side: at `w = 0` the whole vertex type `Fin (2 * 0 + 1) → Bool`
has exactly two elements, so the `support.tail` of any closed walk — a
`Nodup` list — has length at most `2`, while a cycle has length at least `3`
and `support.tail.length = length`. This avoids any edge-membership lemma
(the draft's flagged `Walk.mem_edges` joint is not needed). -/
private theorem acyclic_iff_nodup_zero (y : Fin (2 ^ 0 * (2 * 0)) → Bool) :
    (edgeGraph (2 ^ (0 + 1)) (2 * 0 + 1) (enc 0 y)).IsAcyclic ↔
      Function.Injective (Cslib.BitString.block y) := by
  constructor
  · intro _
    -- Run-20 fix: `Fin (2 ^ 0)` does not reduce to `Fin 1` for instance
    -- synthesis, so the `Subsingleton` instance is supplied by hand.
    haveI : Subsingleton (Fin (2 ^ 0)) :=
      ⟨fun a b => Fin.ext (by
        have ha := a.isLt
        have hb := b.isLt
        simp only [pow_zero] at ha hb
        omega)⟩
    exact Function.injective_of_subsingleton _
  · intro _ v c hc
    have h3 : 3 ≤ c.length := hc.three_le_length
    have hle : c.support.tail.length ≤ Fintype.card (Fin (2 * 0 + 1) → Bool) :=
      hc.support_nodup.length_le_card
    have hcard : Fintype.card (Fin (2 * 0 + 1) → Bool) = 2 := by decide
    have hlen : c.support.tail.length = c.length := by
      have h := c.length_support
      rw [List.length_tail]
      omega
    omega

/-- **(¬ injective → ¬ acyclic), `w ≥ 1`.** If `block y i = block y j` with
`i ≠ j`, the four edges `r — a_i`, `a_i — b`, `b — a_j`, `a_j — r` (where
`b = bLabel w (block y i) = bLabel w (block y j)`) form an explicit 4-cycle.
Trail-ness and the support `Nodup` are the two finite obligations of the
draft's §4; both are discharged from the six pairwise label-distinctness
facts via the `sym2_ne_*` helpers. -/
private theorem not_acyclic_of_not_injective {w : ℕ} (hw : 0 < w)
    (y : Fin (2 ^ w * (2 * w)) → Bool)
    (h : ¬ Function.Injective (Cslib.BitString.block y)) :
    ¬ (edgeGraph (2 ^ (w + 1)) (2 * w + 1) (enc w y)).IsAcyclic := by
  obtain ⟨i, j, hij, hne⟩ :
      ∃ i j, Cslib.BitString.block y i = Cslib.BitString.block y j ∧ i ≠ j := by
    by_contra hcon
    apply h
    intro a b hab
    by_contra hne'
    exact hcon ⟨a, b, hab, hne'⟩
  set r := rootLabel w with hr_def
  set b := bLabel w (Cslib.BitString.block y i) with hb_def
  have hb_eq : b = bLabel w (Cslib.BitString.block y j) := by rw [hb_def, hij]
  -- The six pairwise distinctness facts (and symmetric forms).
  have hne_ri : r ≠ aLabel w i := rootLabel_ne_aLabel hw i
  have hne_rj : r ≠ aLabel w j := rootLabel_ne_aLabel hw j
  have hne_rb : r ≠ b := rootLabel_ne_bLabel hw _
  have hne_ib : aLabel w i ≠ b := aLabel_ne_bLabel hw i _
  have hne_jb : aLabel w j ≠ b := by
    rw [hb_eq]
    exact aLabel_ne_bLabel hw j _
  have hne_ij : aLabel w i ≠ aLabel w j := fun hh => hne (aLabel_injective w hh)
  have hne_ir : aLabel w i ≠ r := hne_ri.symm
  have hne_bj : b ≠ aLabel w j := hne_jb.symm
  have hne_br : b ≠ r := hne_rb.symm
  -- The four adjacencies, from the (proved) edge characterization.
  have adj_ri : (edgeGraph (2 ^ (w + 1)) (2 * w + 1) (enc w y)).Adj r (aLabel w i) := by
    rw [edgeGraph_adj]
    exact ⟨hne_ri, Or.inl ⟨i, Or.inl ⟨rfl, rfl⟩⟩⟩
  have adj_ib : (edgeGraph (2 ^ (w + 1)) (2 * w + 1) (enc w y)).Adj (aLabel w i) b := by
    rw [edgeGraph_adj]
    exact ⟨hne_ib, Or.inr ⟨i, Or.inl ⟨rfl, rfl⟩⟩⟩
  have adj_bj : (edgeGraph (2 ^ (w + 1)) (2 * w + 1) (enc w y)).Adj b (aLabel w j) := by
    rw [edgeGraph_adj]
    exact ⟨hne_bj, Or.inr ⟨j, Or.inr ⟨hb_eq, rfl⟩⟩⟩
  have adj_jr : (edgeGraph (2 ^ (w + 1)) (2 * w + 1) (enc w y)).Adj (aLabel w j) r := by
    rw [edgeGraph_adj]
    exact ⟨hne_rj.symm, Or.inl ⟨j, Or.inr ⟨rfl, rfl⟩⟩⟩
  -- The 4-cycle walk `r → a_i → b → a_j → r`.
  set cyc : (edgeGraph (2 ^ (w + 1)) (2 * w + 1) (enc w y)).Walk r r :=
    SimpleGraph.Walk.cons adj_ri
      (SimpleGraph.Walk.cons adj_ib
        (SimpleGraph.Walk.cons adj_bj
          (SimpleGraph.Walk.cons adj_jr SimpleGraph.Walk.nil))) with hcyc_def
  have hcyc : cyc.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_def]
    refine ⟨?_, ?_, ?_⟩
    · -- IsTrail: run 20 showed `SimpleGraph.Walk.isTrail_cons` is not in the
      -- environment at the pin, so this goes through the definition instead:
      -- `IsTrail` is the structure whose single field is `edges_nodup`, and
      -- the four edges are pairwise distinct by the `sym2_ne_*` helpers.
      rw [hcyc_def]
      refine ⟨?_⟩
      simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil]
      refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_,
        List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩⟩⟩
      · -- `s(r, a_i) ∉ [s(a_i, b), s(b, a_j), s(a_j, r)]`
        -- Run-21 fix (applies to all four `∉`-bullets in this proof): with
        -- `List.mem_cons` in the simp set, the singleton tail `[x]` is
        -- peeled by `mem_cons` (`x = · ∨ · ∈ []`) before `mem_singleton`
        -- can fire, so the last component of each goal is the conjunction
        -- `¬(· = x) ∧ · ∉ []`, not a bare `≠`. Each bullet therefore ends
        -- with the extra component `List.not_mem_nil` (core:
        -- `¬ a ∈ []`, Init/Data/List/Lemmas.lean:352).
        simp only [List.mem_cons, List.mem_singleton, not_or]
        exact ⟨sym2_ne_of_fst_ne hne_ri hne_rb, sym2_ne_of_fst_ne hne_rb hne_rj,
          sym2_ne_of_snd_ne hne_ij hne_ir, List.not_mem_nil⟩
      · -- `s(a_i, b) ∉ [s(b, a_j), s(a_j, r)]`
        simp only [List.mem_cons, List.mem_singleton, not_or]
        exact ⟨sym2_ne_of_fst_ne hne_ib hne_ij, sym2_ne_of_fst_ne hne_ij hne_ir,
          List.not_mem_nil⟩
      · -- `s(b, a_j) ∉ [s(a_j, r)]`
        simp only [List.mem_singleton]
        exact sym2_ne_of_fst_ne hne_bj hne_br
    · -- `cyc ≠ nil`: its length is `4`.
      intro hnil
      have h4 : cyc.length = 4 := by
        rw [hcyc_def]
        rfl
      rw [hnil] at h4
      exact (by decide : (0 : ℕ) ≠ 4) h4
    · -- `support.tail = [a_i, b, a_j, r]` is Nodup, by pairwise distinctness.
      rw [hcyc_def]
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.tail_cons]
      refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_,
        List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩⟩⟩
      · simp only [List.mem_cons, List.mem_singleton, not_or]
        exact ⟨hne_ib, hne_ij, hne_ir, List.not_mem_nil⟩
      · simp only [List.mem_cons, List.mem_singleton, not_or]
        exact ⟨hne_bj, hne_br, List.not_mem_nil⟩
      · simp only [List.mem_singleton]
        exact hne_rj.symm
  intro hac
  exact hac cyc hcyc

/-- **(injective → acyclic), `w ≥ 1` — Route B.** The induced subgraph on the
support finset `S = {r} ∪ range (aLabel w) ∪ range (bLabel w ∘ block y)` has
`|S| = 1 + 2^w + 2^w` vertices and exactly `2^w + 2^w` edges (parametrized by
`Φ : Fin (2^w) ⊕ Fin (2^w)`), and is connected (every vertex reaches `r` in at
most two steps); hence it is a tree, hence acyclic; acyclicity transfers back
to the whole graph by `isAcyclic_of_isAcyclic_induce`, since every edge of
the whole graph has both endpoints in `S` (the edge characterization). -/
private theorem acyclic_of_injective {w : ℕ} (hw : 0 < w)
    (y : Fin (2 ^ w * (2 * w)) → Bool)
    (hinj : Function.Injective (Cslib.BitString.block y)) :
    (edgeGraph (2 ^ (w + 1)) (2 * w + 1) (enc w y)).IsAcyclic := by
  classical
  set G := edgeGraph (2 ^ (w + 1)) (2 * w + 1) (enc w y) with hG_def
  set S : Finset (Fin (2 * w + 1) → Bool) :=
    {rootLabel w} ∪ Finset.univ.image (aLabel w) ∪
      Finset.univ.image (bLabel w ∘ Cslib.BitString.block y) with hS_def
  -- Membership in the support.
  have hrS : rootLabel w ∈ S := by
    rw [hS_def]
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
      (Or.inl (Finset.mem_singleton_self _))))
  have haS : ∀ i : Fin (2 ^ w), aLabel w i ∈ S := by
    intro i
    rw [hS_def]
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))))
  have hbS : ∀ i : Fin (2 ^ w), bLabel w (Cslib.BitString.block y i) ∈ S := by
    intro i
    rw [hS_def]
    exact Finset.mem_union.mpr (Or.inr
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
  -- Cardinality of the support: the three parts are pairwise disjoint.
  have hbinj : Function.Injective (bLabel w ∘ Cslib.BitString.block y) :=
    (bLabel_injective w).comp hinj
  have hdisj1 : Disjoint ({rootLabel w} : Finset (Fin (2 * w + 1) → Bool))
      (Finset.univ.image (aLabel w)) := by
    rw [Finset.disjoint_left]
    intro x hx hxim
    rw [Finset.mem_singleton] at hx
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hxim
    have hxi : aLabel w i = rootLabel w := hi.trans hx
    exact rootLabel_ne_aLabel hw i hxi.symm
  have hdisj2 : Disjoint ({rootLabel w} ∪ Finset.univ.image (aLabel w))
      (Finset.univ.image (bLabel w ∘ Cslib.BitString.block y)) := by
    rw [Finset.disjoint_left]
    intro x hx hxim
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hxim
    simp only [Function.comp_apply] at hj
    rw [Finset.mem_union, Finset.mem_singleton] at hx
    rcases hx with hx | hx
    · have hxj : bLabel w (Cslib.BitString.block y j) = rootLabel w := hj.trans hx
      exact rootLabel_ne_bLabel hw _ hxj.symm
    · obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hx
      have hxj : bLabel w (Cslib.BitString.block y j) = aLabel w i := hj.trans hi.symm
      exact aLabel_ne_bLabel hw i _ hxj.symm
  have hcardS : S.card = 1 + 2 ^ w + 2 ^ w := by
    -- Run-20 fix: a single `Finset.card_univ` / `Fintype.card_fin` — `rw`
    -- rewrites every occurrence of the matched instance (both `univ`s have
    -- the same type `Finset (Fin (2 ^ w))`), so the second copy of each in
    -- the run-20 chain failed with "pattern absent".
    rw [hS_def, Finset.card_union_of_disjoint hdisj2,
      Finset.card_union_of_disjoint hdisj1, Finset.card_singleton,
      Finset.card_image_of_injective _ (aLabel_injective w),
      Finset.card_image_of_injective _ hbinj, Finset.card_univ,
      Fintype.card_fin]
  have hcardS_nat : Nat.card ↥(↑S : Set (Fin (2 * w + 1) → Bool))
      = 1 + 2 ^ w + 2 ^ w := by
    -- Run-20 fix: `Set.Nat.card_coe_set_eq` is not in the environment at the
    -- pin (the current name is the root-level `Nat.card_coe_set_eq`); this
    -- route needs only `Nat.card_eq_finsetCard`, with `↥S` defeq to
    -- `↥(↑S : Set _)`.
    have h : Nat.card ↥S = S.card := Nat.card_eq_finsetCard S
    rw [hcardS] at h
    exact h
  -- The two adjacency families, in `G` and in the induced subgraph.
  have hadj_ra : ∀ i : Fin (2 ^ w), G.Adj (rootLabel w) (aLabel w i) := by
    intro i
    exact (edgeGraph_adj w y _ _).mpr
      ⟨rootLabel_ne_aLabel hw i, Or.inl ⟨i, Or.inl ⟨rfl, rfl⟩⟩⟩
  have hadj_ab : ∀ i : Fin (2 ^ w),
      G.Adj (aLabel w i) (bLabel w (Cslib.BitString.block y i)) := by
    intro i
    exact (edgeGraph_adj w y _ _).mpr
      ⟨aLabel_ne_bLabel hw i _, Or.inr ⟨i, Or.inl ⟨rfl, rfl⟩⟩⟩
  have hadj_ra' : ∀ i : Fin (2 ^ w), (G.induce (↑S : Set _)).Adj
      ⟨rootLabel w, Finset.mem_coe.mpr hrS⟩ ⟨aLabel w i, Finset.mem_coe.mpr (haS i)⟩ :=
    fun i => SimpleGraph.induce_adj.mpr (hadj_ra i)
  have hadj_ab' : ∀ i : Fin (2 ^ w), (G.induce (↑S : Set _)).Adj
      ⟨aLabel w i, Finset.mem_coe.mpr (haS i)⟩
      ⟨bLabel w (Cslib.BitString.block y i), Finset.mem_coe.mpr (hbS i)⟩ :=
    fun i => SimpleGraph.induce_adj.mpr (hadj_ab i)
  -- Connectedness: every vertex of the induced subgraph reaches the root.
  have hreach : ∀ u : ↥(↑S : Set (Fin (2 * w + 1) → Bool)),
      (G.induce (↑S : Set _)).Reachable ⟨rootLabel w, Finset.mem_coe.mpr hrS⟩ u := by
    intro u
    -- Run-20 fix: no `rw [hS_def] at hu` — `u.val`'s elaborated form
    -- contains `↑S` (inside `Subtype.val`'s predicate), so rewriting `S` in
    -- `hu` has a non-type-correct motive. The unfolded membership is
    -- ascribed directly instead (`S` is defeq to its `set` body).
    have hu : u.val ∈ ({rootLabel w} ∪ Finset.univ.image (aLabel w) ∪
        Finset.univ.image (bLabel w ∘ Cslib.BitString.block y) :
        Finset (Fin (2 * w + 1) → Bool)) :=
      Finset.mem_coe.mp u.property
    -- Run-21 fix: `Finset.mem_singleton_iff` does not exist at the pin; the
    -- singleton lemma is `Finset.mem_singleton : b ∈ ({a} : Finset α) ↔
    -- b = a` (Mathlib/Data/Finset/Insert.lean:74). The unknown name poisoned
    -- the whole `simp only`, leaving `hu` unsimplified and cascading into
    -- the `rcases`/`Subtype.ext` failures below. With the right name, `hu`
    -- becomes the three-way split `u.val = rootLabel w ∨ (∃ i, aLabel w i =
    -- u.val) ∨ (∃ i, bLabel w (block y i) = u.val)`, and each case closes
    -- by `Subtype.ext` (flipping the image equations) plus reachability in
    -- zero, one, or two steps (`hadj_ra'`, then `hadj_ab'`).
    -- Run-22 fix: the split above is the *right-nested* form, but
    -- `Finset.mem_union` alone leaves it LEFT-nested — `(root ∨ aLabel) ∨
    -- bLabel`, since `∪` associates left — while the `rcases` pattern
    -- `hval | ⟨i, hval⟩ | ⟨i, hval⟩` assumes right-nesting. In run 22 the
    -- first bullet therefore received the whole `root ∨ aLabel` disjunction
    -- as `hval` (the `Subtype.ext` mismatch at 817), the remaining bullets
    -- lost their binders, and the bLabel case was never closed. `or_assoc`
    -- (Lean core, Init/SimpLemmas: `(a ∨ b) ∨ c ↔ a ∨ (b ∨ c)`) is in the
    -- simp set to normalize the nesting before `rcases` runs; it fires
    -- exactly once, at the top — neither disjunct body contains a `∨`.
    -- With `hu` right-nested, each `⟨i, hval⟩` binds the image witness
    -- `i : Fin (2 ^ w)` intact (the destructed `⟨n + 1 + 1, _⟩` witness in
    -- run 22's leftover goal was an artifact of the mis-nested pattern).
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and, Function.comp_apply, or_assoc] at hu
    rcases hu with hval | ⟨i, hval⟩ | ⟨i, hval⟩
    · have hu_eq : u = ⟨rootLabel w, Finset.mem_coe.mpr hrS⟩ := Subtype.ext hval
      -- Run-23 fix: `rw [hu_eq]` closes this goal itself (the reflexive
      -- `Reachable` goal falls to rw's closing `rfl`); a following `exact`
      -- errored with "No goals to be solved" at 832:6 in run 23 — the ONLY
      -- error in that run. The other two bullets keep their `exact` lines:
      -- their goals are not reflexive, so `rw` leaves them open.
      rw [hu_eq]
    · have hu_eq : u = ⟨aLabel w i, Finset.mem_coe.mpr (haS i)⟩ :=
        Subtype.ext hval.symm
      rw [hu_eq]
      exact ⟨(hadj_ra' i).toWalk⟩
    · have hu_eq : u = ⟨bLabel w (Cslib.BitString.block y i),
          Finset.mem_coe.mpr (hbS i)⟩ := Subtype.ext hval.symm
      rw [hu_eq]
      exact ⟨SimpleGraph.Walk.cons (hadj_ra' i) (hadj_ab' i).toWalk⟩
  have hconn : (G.induce (↑S : Set _)).Connected := by
    have hpre : (G.induce (↑S : Set _)).Preconnected :=
      fun u v => (hreach u).symm.trans (hreach v)
    haveI : Nonempty ↥(↑S : Set (Fin (2 * w + 1) → Bool)) :=
      ⟨⟨rootLabel w, Finset.mem_coe.mpr hrS⟩⟩
    exact ⟨hpre⟩
  -- The induced edge set, parametrized bijectively by `Fin (2^w) ⊕ Fin (2^w)`.
  set Φ : Fin (2 ^ w) ⊕ Fin (2 ^ w) → (G.induce (↑S : Set _)).edgeSet :=
    Sum.elim
      -- Run-20 fix: `SimpleGraph.mem_edgeSet` is not in the environment at
      -- the pin; it is not needed — `edgeSet` is defined so that
      -- `s(a, b) ∈ G.edgeSet` is *definitionally* `G.Adj a b` (that is why
      -- `mem_edgeSet` is an `Iff.rfl` where it exists), so the adjacency
      -- proofs serve as the membership proofs directly.
      (fun i => ⟨s(⟨rootLabel w, Finset.mem_coe.mpr hrS⟩,
          ⟨aLabel w i, Finset.mem_coe.mpr (haS i)⟩),
        hadj_ra' i⟩)
      (fun i => ⟨s(⟨aLabel w i, Finset.mem_coe.mpr (haS i)⟩,
          ⟨bLabel w (Cslib.BitString.block y i), Finset.mem_coe.mpr (hbS i)⟩),
        hadj_ab' i⟩) with hΦ_def
  have hmk : ∀ a b : ↥(↑S : Set (Fin (2 * w + 1) → Bool)),
      Sym2.map Subtype.val s(a, b) = s(a.val, b.val) := fun a b => rfl
  have hΦ_inj : Function.Injective Φ := by
    intro x y hxy
    have h2 : Sym2.map Subtype.val (Φ x).val = Sym2.map Subtype.val (Φ y).val :=
      congrArg (fun e => Sym2.map Subtype.val e.val) hxy
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        simp only [hΦ_def, Sum.elim_inl, hmk] at h2
        rw [Sym2.eq, Sym2.rel_iff] at h2
        rcases h2 with ⟨-, h2⟩ | ⟨h2, -⟩
        · rw [aLabel_injective w h2]
        · exact absurd h2 (rootLabel_ne_aLabel hw j)
      | inr j =>
        simp only [hΦ_def, Sum.elim_inl, Sum.elim_inr, hmk] at h2
        rw [Sym2.eq, Sym2.rel_iff] at h2
        rcases h2 with ⟨h2, -⟩ | ⟨h2, -⟩
        · exact absurd h2 (rootLabel_ne_aLabel hw j)
        · exact absurd h2 (rootLabel_ne_bLabel hw _)
    | inr i =>
      cases y with
      | inl j =>
        simp only [hΦ_def, Sum.elim_inl, Sum.elim_inr, hmk] at h2
        rw [Sym2.eq, Sym2.rel_iff] at h2
        rcases h2 with ⟨h2, -⟩ | ⟨-, h2⟩
        · exact absurd h2 (rootLabel_ne_aLabel hw i).symm
        · exact absurd h2 (rootLabel_ne_bLabel hw _).symm
      | inr j =>
        simp only [hΦ_def, Sum.elim_inr, hmk] at h2
        rw [Sym2.eq, Sym2.rel_iff] at h2
        rcases h2 with ⟨h2, -⟩ | ⟨h2, -⟩
        · rw [aLabel_injective w h2]
        · exact absurd h2 (aLabel_ne_bLabel hw i _)
  have hΦ_surj : Function.Surjective Φ := by
    intro e
    obtain ⟨⟨u, v⟩, huv⟩ := Quot.exists_rep e.val
    have hadj : (G.induce (↑S : Set _)).Adj u v := by
      have he : s(u, v) ∈ (G.induce (↑S : Set _)).edgeSet := by
        have hprop := e.property
        rw [← huv] at hprop
        exact hprop
      -- Run-20 fix: as in `Φ`'s definition, membership in `edgeSet` is
      -- definitionally adjacency, so `he` itself is the adjacency proof.
      exact he
    have hadjG : G.Adj u.val v.val := SimpleGraph.induce_adj.mp hadj
    obtain ⟨-, hcases⟩ := (edgeGraph_adj w y u.val v.val).mp hadjG
    rcases hcases with ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · -- `u = r`, `v = a_i`: the edge is `Φ (inl i)`.
      refine ⟨Sum.inl i, ?_⟩
      apply Subtype.ext
      show (Φ (Sum.inl i)).val = e.val
      rw [← huv]
      -- ⚠ the `show`/defeq step of header item 27(iii): `(Φ (Sum.inl i)).val`
      -- must unfold (through the `set` definition and `Sum.elim`) to the
      -- explicit pair below.
      show s(⟨rootLabel w, Finset.mem_coe.mpr hrS⟩,
          ⟨aLabel w i, Finset.mem_coe.mpr (haS i)⟩) = s(u, v)
      have hu' : (⟨rootLabel w, Finset.mem_coe.mpr hrS⟩ :
          ↥(↑S : Set (Fin (2 * w + 1) → Bool))) = u := Subtype.ext h1.symm
      have hv' : (⟨aLabel w i, Finset.mem_coe.mpr (haS i)⟩ :
          ↥(↑S : Set (Fin (2 * w + 1) → Bool))) = v := Subtype.ext h2.symm
      rw [hu', hv']
    · -- `u = a_i`, `v = r`: the edge is `Φ (inl i)`, with the pair swapped.
      refine ⟨Sum.inl i, ?_⟩
      apply Subtype.ext
      show (Φ (Sum.inl i)).val = e.val
      rw [← huv]
      show s(⟨rootLabel w, Finset.mem_coe.mpr hrS⟩,
          ⟨aLabel w i, Finset.mem_coe.mpr (haS i)⟩) = s(u, v)
      have hu' : (⟨aLabel w i, Finset.mem_coe.mpr (haS i)⟩ :
          ↥(↑S : Set (Fin (2 * w + 1) → Bool))) = u := Subtype.ext h1.symm
      have hv' : (⟨rootLabel w, Finset.mem_coe.mpr hrS⟩ :
          ↥(↑S : Set (Fin (2 * w + 1) → Bool))) = v := Subtype.ext h2.symm
      rw [hu', hv']
      exact Sym2.eq_swap
    · -- `u = a_i`, `v = b_i`: the edge is `Φ (inr i)`.
      refine ⟨Sum.inr i, ?_⟩
      apply Subtype.ext
      show (Φ (Sum.inr i)).val = e.val
      rw [← huv]
      show s(⟨aLabel w i, Finset.mem_coe.mpr (haS i)⟩,
          ⟨bLabel w (Cslib.BitString.block y i), Finset.mem_coe.mpr (hbS i)⟩) = s(u, v)
      have hu' : (⟨aLabel w i, Finset.mem_coe.mpr (haS i)⟩ :
          ↥(↑S : Set (Fin (2 * w + 1) → Bool))) = u := Subtype.ext h1.symm
      have hv' : (⟨bLabel w (Cslib.BitString.block y i), Finset.mem_coe.mpr (hbS i)⟩ :
          ↥(↑S : Set (Fin (2 * w + 1) → Bool))) = v := Subtype.ext h2.symm
      rw [hu', hv']
    · -- `u = b_i`, `v = a_i`: the edge is `Φ (inr i)`, with the pair swapped.
      refine ⟨Sum.inr i, ?_⟩
      apply Subtype.ext
      show (Φ (Sum.inr i)).val = e.val
      rw [← huv]
      show s(⟨aLabel w i, Finset.mem_coe.mpr (haS i)⟩,
          ⟨bLabel w (Cslib.BitString.block y i), Finset.mem_coe.mpr (hbS i)⟩) = s(u, v)
      have hu' : (⟨bLabel w (Cslib.BitString.block y i), Finset.mem_coe.mpr (hbS i)⟩ :
          ↥(↑S : Set (Fin (2 * w + 1) → Bool))) = u := Subtype.ext h1.symm
      have hv' : (⟨aLabel w i, Finset.mem_coe.mpr (haS i)⟩ :
          ↥(↑S : Set (Fin (2 * w + 1) → Bool))) = v := Subtype.ext h2.symm
      rw [hu', hv']
      exact Sym2.eq_swap
  have hedge : Nat.card (G.induce (↑S : Set _)).edgeSet = 2 ^ w + 2 ^ w := by
    have h := Nat.card_eq_of_bijective Φ ⟨hΦ_inj, hΦ_surj⟩
    -- Run-20 fix: one `Nat.card_fin` (both `Fin (2 ^ w)` occurrences are
    -- the same instance), and the equation comes out in the symmetric
    -- direction, closed by `h.symm` rather than `rwa`.
    rw [Nat.card_sum, Nat.card_fin] at h
    exact h.symm
  -- The induced subgraph is a tree, hence acyclic.
  have htree : (G.induce (↑S : Set _)).IsTree :=
    -- Run-20 fix: the graph argument of `isTree_iff_connected_and_card` is
    -- implicit at the pin (the run-20 application to `_` failed with
    -- "function expected"); the card equation in the iff is
    -- `Nat.card edgeSet + 1 = Nat.card V`, closed by `omega` from `hedge`
    -- and `hcardS_nat`.
    SimpleGraph.isTree_iff_connected_and_card.mpr
      ⟨hconn, by have h1 := hedge; have h2 := hcardS_nat; omega⟩
  -- Transfer back: every `G`-edge has both endpoints in `S`.
  refine isAcyclic_of_isAcyclic_induce (s := (↑S : Set _)) ?_ htree.isAcyclic
  intro u v hadj
  obtain ⟨-, hcases⟩ := (edgeGraph_adj w y u v).mp hadj
  rcases hcases with ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · constructor
    · rw [h1]; exact Finset.mem_coe.mpr hrS
    · rw [h2]; exact Finset.mem_coe.mpr (haS i)
  · constructor
    · rw [h1]; exact Finset.mem_coe.mpr (haS i)
    · rw [h2]; exact Finset.mem_coe.mpr hrS
  · constructor
    · rw [h1]; exact Finset.mem_coe.mpr (haS i)
    · rw [h2]; exact Finset.mem_coe.mpr (hbS i)
  · constructor
    · rw [h1]; exact Finset.mem_coe.mpr (hbS i)
    · rw [h2]; exact Finset.mem_coe.mpr (haS i)

/-- **Core lemma (M4).** The hard-family graph is acyclic iff the words are pairwise
distinct — where the right side is the exact unfolding of
`Cslib.Circuits.Boolean.elementDistinctness` verified at the pin:
`elementDistinctness m k = fun x => decide (Function.Injective (Cslib.BitString.block x))`. -/
theorem acyclic_iff_nodup (w : ℕ) (y : Fin (2 ^ w * (2 * w)) → Bool) :
    (edgeGraph (2 ^ (w + 1)) (2 * w + 1) (enc w y)).IsAcyclic ↔
      Function.Injective (Cslib.BitString.block y) := by
  rcases Nat.eq_zero_or_pos w with hw | hw
  · subst hw
    exact acyclic_iff_nodup_zero y
  · constructor
    · intro hac
      by_contra hnot
      exact not_acyclic_of_not_injective hw y hnot hac
    · intro hinj
      exact acyclic_of_injective hw y hinj

/-- **Glue identity (M4/M5).** Acyclicity of the encoded input is element distinctness
of the input, as Boolean values. -/
theorem graphAcyclicity_enc (w : ℕ) (y : Fin (2 ^ w * (2 * w)) → Bool) :
    graphAcyclicity (2 ^ (w + 1)) (2 * w + 1) (enc w y) =
      elementDistinctness (2 ^ w) (2 * w) y := by
  unfold graphAcyclicity elementDistinctness
  exact decide_eq_decide.mpr (acyclic_iff_nodup w y)

end AcyclicityBound

/-! ## The input-substitution lemma (plan §5) — construction and size proved;
the evaluation characterization is M3.

Construction: prepend two constant gates (gate `0` computes `false`, gate `1`
computes `true`, both reading input node `0`, which exists since `0 < N`); gate
`k + 2` of the new circuit is gate `k` of `C` with sources remapped by `substNode`.
Honest overhead: Weis's prose says "no larger size", which holds in a model where
constants are free; the internal `Circuit` model has no constant node, so we pay
exactly 2 gates once. The paper states this plainly (plan §5). -/

namespace CircuitLowerBound

namespace Circuit

/-- Remap a node of `C` visible from gate `k` — a member of `Fin (N' + k)` — to the
corresponding node of the substituted circuit, a member of `Fin (N + (k + 2))`:
an input node goes to its constant gate (if `σ` says constant) or to the input it
names; a gate node `g` goes to gate `g + 2`. -/
def substNode {N N' : ℕ} (σ : Fin N' → Bool ⊕ Fin N) (k : ℕ) (j : Fin (N' + k)) :
    Fin (N + (k + 2)) :=
  if h : (j : ℕ) < N' then
    match σ ⟨j.val, h⟩ with
    | .inl c => ⟨N + (if c then 1 else 0), by split <;> omega⟩
    | .inr i => Fin.castAdd (k + 2) i
  else
    ⟨N + ((j : ℕ) - N' + 2), by have hj := j.isLt; omega⟩

/-- The substituted circuit: `C` pre-fed with the projection `σ`. -/
def subst {N N' : ℕ} (C : Circuit N') (σ : Fin N' → Bool ⊕ Fin N) (hN : 0 < N) :
    Circuit N where
  size := C.size + 2
  op := fun k =>
    if h0 : (k : ℕ) = 0 then fun _ _ => false
    else if h1 : (k : ℕ) = 1 then fun _ _ => true
    else C.op ⟨k.val - 2, by have hk := k.isLt; omega⟩
  src₁ := fun k =>
    if hk : (k : ℕ) < 2 then ⟨0, by have := k.isLt; omega⟩
    else Fin.cast (by have hk2 := k.isLt; omega)
      (substNode σ (k.val - 2) (C.src₁ ⟨k.val - 2, by have := k.isLt; omega⟩))
  src₂ := fun k =>
    if hk : (k : ℕ) < 2 then ⟨0, by have := k.isLt; omega⟩
    else Fin.cast (by have hk2 := k.isLt; omega)
      (substNode σ (k.val - 2) (C.src₂ ⟨k.val - 2, by have := k.isLt; omega⟩))
  out := substNode σ C.size C.out

theorem subst_size {N N' : ℕ} (C : Circuit N') (σ : Fin N' → Bool ⊕ Fin N)
    (hN : 0 < N) : (C.subst σ hN).size = C.size + 2 := rfl

-- === M1 DRAFT for `Circuit.subst_val` (CLAIMED/unverified: no local pinned
-- Lean environment exists; compilation is unverified, CI is the test). ===
-- Definitions relied on, all read directly from the sources in this repo:
-- `Circuit.val` (recursion on a Nat index), `Circuit.val_gate`,
-- `Circuit.src` / `Circuit.src_lt` (CircuitLowerBound.lean), and
-- `substNode` / `subst` / `subst_size` (this file). No definitional fact
-- beyond those texts is assumed.
-- UNVERIFIED tactic-level points (flagged for the CI run to check):
--  U1. Unfolding the `op`/`src₁`/`src₂` projections of the `subst`
--      structure instance, via `simp only [subst]` / definitional `rfl`.
--  U2. Default simp-set computation of `Fin.cast` / `Fin.castLE` /
--      `Fin.castAdd` indices (the repo itself uses plain `by simp` for
--      `Fin.castAdd` indices, CircuitLowerBound.lean, `tr_wireIdx`).
--  U3. `dite`/`match` unfolding of `substNode` via `unfold` + `dif_pos` /
--      `dif_neg`, and `rw` matching across proof terms inside `Fin.mk`
--      (proof irrelevance is expected to make the indices match).

/-- `substNode`'s node index depends only on the input node's index, not on
the size parameter `k` (different `k` give different `Fin` types, so this is
stated for the natural-number indices). -/
theorem substNode_val_eq_of_val_eq {N N' : ℕ} {σ : Fin N' → Bool ⊕ Fin N}
    {k₁ k₂ : ℕ} {j₁ : Fin (N' + k₁)} {j₂ : Fin (N' + k₂)}
    (h : (j₁ : ℕ) = (j₂ : ℕ)) :
    (substNode σ k₁ j₁ : ℕ) = (substNode σ k₂ j₂ : ℕ) := by
  by_cases hlt : (j₁ : ℕ) < N'
  · have hlt2 : (j₂ : ℕ) < N' := h ▸ hlt
    have hfin : (⟨j₁.val, hlt⟩ : Fin N') = ⟨j₂.val, hlt2⟩ := Fin.ext h
    unfold substNode
    rw [dif_pos hlt, dif_pos hlt2, hfin]
    cases σ ⟨j₂.val, hlt2⟩ with
    | inl c => rfl
    | inr i => simp
  · have hge2 : ¬ (j₂ : ℕ) < N' := by omega
    unfold substNode
    rw [dif_neg hlt, dif_neg hge2]
    simp only [Fin.val_mk]
    omega

/-- Constant gate `0` of the substituted circuit computes `false`. -/
theorem subst_op_zero {N N' : ℕ} (C : Circuit N') (σ : Fin N' → Bool ⊕ Fin N)
    (hN : 0 < N) {k : Fin (C.subst σ hN).size} (hk : (k : ℕ) = 0) :
    (C.subst σ hN).op k = fun _ _ => false := by
  have hk' : k = ⟨0, by have h1 := subst_size C σ hN; omega⟩ := Fin.ext hk
  exact (congrArg (C.subst σ hN).op hk').trans rfl

/-- Constant gate `1` of the substituted circuit computes `true`. -/
theorem subst_op_one {N N' : ℕ} (C : Circuit N') (σ : Fin N' → Bool ⊕ Fin N)
    (hN : 0 < N) {k : Fin (C.subst σ hN).size} (hk : (k : ℕ) = 1) :
    (C.subst σ hN).op k = fun _ _ => true := by
  have hk' : k = ⟨1, by have h1 := subst_size C σ hN; omega⟩ := Fin.ext hk
  exact (congrArg (C.subst σ hN).op hk').trans rfl

/-- Gate `g + 2` of the substituted circuit is gate `g` of `C`. -/
theorem subst_op_gate {N N' : ℕ} (C : Circuit N') (σ : Fin N' → Bool ⊕ Fin N)
    (hN : 0 < N) (g : Fin C.size) :
    (C.subst σ hN).op
        ⟨(g : ℕ) + 2, by have h1 := subst_size C σ hN; have h2 := g.isLt; omega⟩
      = C.op g := by
  have hidx : (⟨(g : ℕ) + 2 - 2, by have h2 := g.isLt; omega⟩ : Fin C.size) = g :=
    Fin.ext (by simp)
  simp only [subst, Fin.val_mk]
  rw [dif_neg (by omega : ¬ ((g : ℕ) + 2) = 0),
    dif_neg (by omega : ¬ ((g : ℕ) + 2) = 1), hidx]

/-- The sources of gate `g + 2` of the substituted circuit, as node indices,
are the `substNode` images (at size `C.size`) of gate `g`'s sources in `C`. -/
theorem subst_src_val {N N' : ℕ} (C : Circuit N') (σ : Fin N' → Bool ⊕ Fin N)
    (hN : 0 < N) (g : Fin C.size) (b : Bool) :
    ((C.subst σ hN).src
        ⟨(g : ℕ) + 2, by have h1 := subst_size C σ hN; have h2 := g.isLt; omega⟩ b
      : ℕ)
      = (substNode σ C.size (C.src g b) : ℕ) := by
  cases b
  · have e1 : ((C.subst σ hN).src₁
          ⟨(g : ℕ) + 2, by have h1 := subst_size C σ hN; have h2 := g.isLt; omega⟩
        : ℕ) = (substNode σ g (C.src₁ g) : ℕ) := by
      simp only [subst, Fin.val_mk]
      rw [dif_neg (by omega : ¬ ((g : ℕ) + 2) < 2)]
      simp
      have hgate : (⟨(g : ℕ) + 2 - 2, by have h2 := g.isLt; omega⟩ : Fin C.size)
          = g := Fin.ext (by simp)
      exact substNode_val_eq_of_val_eq
        (congrArg (fun t : Fin C.size => (C.src₁ t : ℕ)) hgate)
    have e2 : (C.src₁ g : ℕ) = (C.src g false : ℕ) := by simp [Circuit.src]
    calc ((C.subst σ hN).src
            ⟨(g : ℕ) + 2, by have h1 := subst_size C σ hN; have h2 := g.isLt; omega⟩
            false : ℕ)
        = ((C.subst σ hN).src₁
            ⟨(g : ℕ) + 2, by have h1 := subst_size C σ hN; have h2 := g.isLt; omega⟩
          : ℕ) := by simp [Circuit.src]
      _ = (substNode σ g (C.src₁ g) : ℕ) := e1
      _ = (substNode σ C.size (C.src g false) : ℕ) :=
          substNode_val_eq_of_val_eq e2
  · have e1 : ((C.subst σ hN).src₂
          ⟨(g : ℕ) + 2, by have h1 := subst_size C σ hN; have h2 := g.isLt; omega⟩
        : ℕ) = (substNode σ g (C.src₂ g) : ℕ) := by
      simp only [subst, Fin.val_mk]
      rw [dif_neg (by omega : ¬ ((g : ℕ) + 2) < 2)]
      simp
      have hgate : (⟨(g : ℕ) + 2 - 2, by have h2 := g.isLt; omega⟩ : Fin C.size)
          = g := Fin.ext (by simp)
      exact substNode_val_eq_of_val_eq
        (congrArg (fun t : Fin C.size => (C.src₂ t : ℕ)) hgate)
    have e2 : (C.src₂ g : ℕ) = (C.src g true : ℕ) := by simp [Circuit.src]
    calc ((C.subst σ hN).src
            ⟨(g : ℕ) + 2, by have h1 := subst_size C σ hN; have h2 := g.isLt; omega⟩
            true : ℕ)
        = ((C.subst σ hN).src₂
            ⟨(g : ℕ) + 2, by have h1 := subst_size C σ hN; have h2 := g.isLt; omega⟩
          : ℕ) := by simp [Circuit.src]
      _ = (substNode σ g (C.src₂ g) : ℕ) := e1
      _ = (substNode σ C.size (C.src g true) : ℕ) :=
          substNode_val_eq_of_val_eq e2


/-- **Node-value characterization (M3).** Every node of `C`, remapped, evaluates in
the substituted circuit to its value in `C` on the encoded input. Proof route
(plan §5): strong induction on node index, mirroring `node_eq_val` / `val_gate`,
with the two constant gates evaluating to their constants by `val_gate`. -/
theorem subst_val {N N' : ℕ} (C : Circuit N') (σ : Fin N' → Bool ⊕ Fin N) (hN : 0 < N)
    (y : Fin N → Bool) (j : Fin (N' + C.size)) :
    (C.subst σ hN).val y (substNode σ C.size j) =
      C.val (fun t => Sum.elim id y (σ t)) j := by
  suffices H : ∀ i (j : Fin (N' + C.size)), (j : ℕ) = i →
      (C.subst σ hN).val y (substNode σ C.size j) =
        C.val (fun t => Sum.elim id y (σ t)) j from H _ j rfl
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro j hj
    by_cases hin : (j : ℕ) < N'
    · -- Input node of `C`: the encoded input at `j` is `σ ⟨j.val, hin⟩`, and
      -- `substNode` sends `j` to its constant gate or to the named input.
      have hC : C.val (fun t => Sum.elim id y (σ t)) j
          = Sum.elim id y (σ ⟨j.val, hin⟩) := by simp [val, hin]
      rw [hC]
      cases hσ : σ ⟨j.val, hin⟩ with
      | inl c =>
        cases c
        · have hnode : (substNode σ C.size j : ℕ) = N + 0 := by
            unfold substNode
            rw [dif_pos hin, hσ]
            simp
          have hgate : (C.subst σ hN).val y (N + 0) = false := by
            have hg := (C.subst σ hN).val_gate y
              ⟨0, by have h1 := subst_size C σ hN; omega⟩
            rw [subst_op_zero C σ hN
              (k := ⟨0, by have h1 := subst_size C σ hN; omega⟩) rfl] at hg
            simpa using hg
          rw [hnode]
          simpa using hgate
        · have hnode : (substNode σ C.size j : ℕ) = N + 1 := by
            unfold substNode
            rw [dif_pos hin, hσ]
            simp
          have hgate : (C.subst σ hN).val y (N + 1) = true := by
            have hg := (C.subst σ hN).val_gate y
              ⟨1, by have h1 := subst_size C σ hN; omega⟩
            rw [subst_op_one C σ hN
              (k := ⟨1, by have h1 := subst_size C σ hN; omega⟩) rfl] at hg
            simpa using hg
          rw [hnode]
          simpa using hgate
      | inr i =>
        have hnode : (substNode σ C.size j : ℕ) = (i : ℕ) := by
          unfold substNode
          rw [dif_pos hin, hσ]
          simp
        have hval : (C.subst σ hN).val y (i : ℕ) = y i := by
          rw [val, dite_eq_left i.isLt]
        rw [hnode]
        simpa using hval
    · -- Gate node of `C`, `j = N' + g`: `substNode` sends it to gate
      -- `g + 2` of the substituted circuit, whose op and sources match
      -- gate `g` of `C` (sources by the induction hypothesis).
      set g : Fin C.size := ⟨(j : ℕ) - N', by have hj2 := j.isLt; omega⟩ with hgdef
      have hjg : (j : ℕ) = N' + (g : ℕ) := by
        simp only [hgdef, Fin.val_mk]
        omega
      have hnode : (substNode σ C.size j : ℕ) = N + ((g : ℕ) + 2) := by
        unfold substNode
        rw [dif_neg hin]
      have hsrc : ∀ b : Bool,
          (C.subst σ hN).val y ((C.subst σ hN).src
              ⟨(g : ℕ) + 2, by have h1 := subst_size C σ hN; have h2 := g.isLt; omega⟩
              b)
            = C.val (fun t => Sum.elim id y (σ t)) (C.src g b) := by
        intro b
        have e := subst_src_val C σ hN g b
        have e2 : (C.subst σ hN).val y ((C.subst σ hN).src
                ⟨(g : ℕ) + 2, by have h1 := subst_size C σ hN; have h2 := g.isLt; omega⟩
                b)
              = (C.subst σ hN).val y (substNode σ C.size (C.src g b)) :=
          congrArg (fun m : ℕ => (C.subst σ hN).val y m) e
        rw [e2]
        exact ih _ (by have hlt := C.src_lt g b; omega) _ rfl
      have hD : (C.subst σ hN).val y (N + ((g : ℕ) + 2))
          = C.op g (C.val (fun t => Sum.elim id y (σ t)) (C.src g false))
              (C.val (fun t => Sum.elim id y (σ t)) (C.src g true)) := by
        have hg := (C.subst σ hN).val_gate y
          ⟨(g : ℕ) + 2, by have h1 := subst_size C σ hN; have h2 := g.isLt; omega⟩
        rw [subst_op_gate C σ hN g, hsrc false, hsrc true] at hg
        simpa using hg
      rw [hnode, hjg]
      exact hD.trans (C.val_gate (fun t => Sum.elim id y (σ t)) g).symm

/-- **Substitution lemma (M3).** The substituted circuit computes `C` pre-composed
with the projection. Follows from `subst_val` at `j = C.out`, since `subst`'s
output node is `substNode σ C.size C.out` by construction. -/
theorem subst_eval {N N' : ℕ} (C : Circuit N') (σ : Fin N' → Bool ⊕ Fin N) (hN : 0 < N)
    (y : Fin N → Bool) :
    (C.subst σ hN).eval y = C.eval (fun t => Sum.elim id y (σ t)) := by
  unfold Circuit.eval
  exact subst_val C σ hN y C.out

end Circuit

end CircuitLowerBound

namespace AcyclicityBound

/-! ## Headline theorems (plan §2) — statements; proofs are M5 (plan §6 steps 1–4),
following Weis's `cslib_lower_bound` / `cslib_superlinear` / `full_basis_complexity` /
`deMorgan_complexity` step for step once M3 and M4 land. -/

open OAI.LinearAlgebra.MatrixExponent in
/-- Explicit form: the distinctness bound transferred to acyclicity circuits.
The `+48` (vs Weis's `+12`) is the substitution overhead of plan §5, stated honestly:
the internal circuit model has no constant node, so substitution pays exactly two
constant gates once, and `18 * (size + 2) + 12 = 18 * size + 48`. -/
theorem acyclicity_lower_bound :
    ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ w : ℕ in Filter.atTop,
      ∀ {S : Signature} (I : Interpretation S Bool)
        (C : Cslib.Circuits.Circuit S (2 ^ (w + 1) * (2 * (2 * w + 1))) 1),
        C.FanInAtMost 2 →
        C.Computes I (single (graphAcyclicity (2 ^ (w + 1)) (2 * w + 1))) →
          ((2 ^ w * (2 * w) : ℕ) : ℝ) * (w : ℝ) ^ σ <
            18 * C.size + 6 * ((2 ^ w * (2 * w) : ℕ) : ℝ) + 48 := by
  obtain ⟨σ, hσ, hev⟩ := CircuitLowerBound.circuit_lower_bound
  refine ⟨σ, hσ, ?_⟩
  filter_upwards [hev, Filter.eventually_ge_atTop 1] with w hw hw1
  intro S I C hfan hcomp
  have hn : 0 < 2 ^ (w + 1) * (2 * (2 * w + 1)) := by positivity
  have hN : 0 < 2 ^ w * (2 * w) := by positivity
  have hD : ∀ z : Fin (2 ^ (w + 1) * (2 * (2 * w + 1))) → Bool,
      (CircuitLowerBound.ofProgram I hn C.program
        (CircuitLowerBound.wireIdx (C.outputs 0))).eval z =
        graphAcyclicity (2 ^ (w + 1)) (2 * w + 1) z := by
    intro z
    rw [CircuitLowerBound.ofProgram_eval I hn C hfan z]
    exact congrFun (hcomp z) 0
  have hC' : CircuitLowerBound.Computes w (CircuitLowerBound.layout w)
      ((CircuitLowerBound.ofProgram I hn C.program
          (CircuitLowerBound.wireIdx (C.outputs 0))).subst (sigma w) hN) :=
    CircuitLowerBound.computes_of_ed _ (fun y => by
      rw [CircuitLowerBound.Circuit.subst_eval]
      show (CircuitLowerBound.ofProgram I hn C.program
          (CircuitLowerBound.wireIdx (C.outputs 0))).eval (enc w y) =
        elementDistinctness (2 ^ w) (2 * w) y
      rw [hD (enc w y)]
      exact graphAcyclicity_enc w y)
  have hb := hw (CircuitLowerBound.layout w) _ hC'
  have hl : (listBits w : ℝ) = ((2 ^ w * (2 * w) : ℕ) : ℝ) := by
    unfold listBits
    push_cast
    ring
  rw [hl] at hb
  have hsize : ((CircuitLowerBound.ofProgram I hn C.program
        (CircuitLowerBound.wireIdx (C.outputs 0))).subst (sigma w) hN).size =
      C.size + 2 :=
    CircuitLowerBound.Circuit.subst_size _ _ _
  have hsizeR : (((CircuitLowerBound.ofProgram I hn C.program
        (CircuitLowerBound.wireIdx (C.outputs 0))).subst (sigma w) hN).size : ℝ) =
      (C.size : ℝ) + 2 := by
    exact_mod_cast hsize
  linarith

/-- Superlinear form (the headline). -/
theorem acyclicity_superlinear (c : ℝ) :
    ∀ᶠ w : ℕ in Filter.atTop,
      ∀ {S : Signature} (I : Interpretation S Bool)
        (C : Cslib.Circuits.Circuit S (2 ^ (w + 1) * (2 * (2 * w + 1))) 1),
        C.FanInAtMost 2 →
        C.Computes I (single (graphAcyclicity (2 ^ (w + 1)) (2 * w + 1))) →
          c * ((2 ^ (w + 1) * (2 * (2 * w + 1)) : ℕ) : ℝ) < C.size := by
  obtain ⟨σ, hσ, hev⟩ := acyclicity_lower_bound
  have ht : Filter.Tendsto (fun w : ℕ => (w : ℝ) ^ σ) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hσ).comp tendsto_natCast_atTop_atTop
  filter_upwards [hev, ht.eventually_ge_atTop (18 * (6 * c + 1) + 6 + 36),
    Filter.eventually_ge_atTop 1] with w hw hpow hw1
  intro S I C hfan hcomp
  have hb := hw I C hfan hcomp
  have hN : (1 : ℝ) ≤ ((2 ^ w * (2 * w) : ℕ) : ℝ) := by
    have h1 : 1 ≤ 2 ^ w * (2 * w) := by
      have h2 := Nat.one_le_two_pow (n := w)
      have h3 : (1 : ℕ) ≤ 2 * w := by omega
      have h4 := Nat.mul_le_mul h2 h3
      simpa using h4
    exact_mod_cast h1
  have hN'le : ((2 ^ (w + 1) * (2 * (2 * w + 1)) : ℕ) : ℝ) ≤
      6 * ((2 ^ w * (2 * w) : ℕ) : ℝ) := by
    have hnat : 2 ^ (w + 1) * (2 * (2 * w + 1)) ≤ 6 * (2 ^ w * (2 * w)) := by
      have hkey : 2 * (2 * (2 * w + 1)) ≤ 6 * (2 * w) := by omega
      calc 2 ^ (w + 1) * (2 * (2 * w + 1))
          = 2 ^ w * (2 * (2 * (2 * w + 1))) := by
            rw [pow_succ]; ring
        _ ≤ 2 ^ w * (6 * (2 * w)) := Nat.mul_le_mul (le_refl _) hkey
        _ = 6 * (2 ^ w * (2 * w)) := by ring
    exact_mod_cast hnat
  have hmul : ((2 ^ w * (2 * w) : ℕ) : ℝ) * (18 * (6 * c + 1) + 6 + 36) ≤
      ((2 ^ w * (2 * w) : ℕ) : ℝ) * (w : ℝ) ^ σ :=
    mul_le_mul_of_nonneg_left hpow (by positivity)
  by_cases hc : 0 ≤ c
  · have hcN' : c * ((2 ^ (w + 1) * (2 * (2 * w + 1)) : ℕ) : ℝ) ≤
        c * (6 * ((2 ^ w * (2 * w) : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hN'le hc
    nlinarith
  · have hN'pos : (0 : ℝ) < ((2 ^ (w + 1) * (2 * (2 * w + 1)) : ℕ) : ℝ) := by
      have hpos : 0 < 2 ^ (w + 1) * (2 * (2 * w + 1)) := by positivity
      exact_mod_cast hpos
    have hneg : c * ((2 ^ (w + 1) * (2 * (2 * w + 1)) : ℕ) : ℝ) < 0 := by
      have hpos' : (0 : ℝ) < (-c) * ((2 ^ (w + 1) * (2 * (2 * w + 1)) : ℕ) : ℝ) :=
        mul_pos (by linarith) hN'pos
      linarith
    have hsize : (0 : ℝ) ≤ (C.size : ℝ) := Nat.cast_nonneg _
    linarith

/-- Natural-number complexity form over CSLib's full binary basis. -/
theorem acyclicity_complexity (c : ℕ) :
    ∀ᶠ w : ℕ in Filter.atTop,
      c * (2 ^ (w + 1) * (2 * (2 * w + 1))) <
        complexity (fullInterpretation : Interpretation (fullSignature 2 Bool) Bool)
          (single (graphAcyclicity (2 ^ (w + 1)) (2 * w + 1))) := by
  filter_upwards [acyclicity_superlinear (c : ℝ)] with w hw
  obtain ⟨C, hC, hsize⟩ :=
    Cslib.Circuits.exists_computesOn_size_eq_complexityOn
      (I := (fullInterpretation : Interpretation (fullSignature 2 Bool) Bool))
      (S := Set.univ) (f := single (graphAcyclicity (2 ^ (w + 1)) (2 * w + 1)))
  change C.size = complexity _ _ at hsize
  rw [← hsize]
  have h := hw _ C (CircuitLowerBound.fanIn_full C.program) (fun x => hC (Set.mem_univ x))
  have : ((c * (2 ^ (w + 1) * (2 * (2 * w + 1))) : ℕ) : ℝ) < C.size := by
    push_cast at h ⊢; linarith
  exact_mod_cast this

/-- De Morgan form, by the same pattern as Weis's `deMorgan_complexity`. -/
theorem acyclicity_deMorgan_complexity (c : ℕ) :
    ∀ᶠ w : ℕ in Filter.atTop,
      c * (2 ^ (w + 1) * (2 * (2 * w + 1))) <
        complexity Cslib.Circuits.Boolean.interpretation
          (single (graphAcyclicity (2 ^ (w + 1)) (2 * w + 1))) := by
  filter_upwards [acyclicity_superlinear (c : ℝ)] with w hw
  obtain ⟨C, hC, hsize⟩ :=
    Cslib.Circuits.exists_computesOn_size_eq_complexityOn
      (I := Cslib.Circuits.Boolean.interpretation)
      (S := Set.univ) (f := single (graphAcyclicity (2 ^ (w + 1)) (2 * w + 1)))
  change C.size = complexity _ _ at hsize
  rw [← hsize]
  have h := hw _ C C.fanInAtMost_two (fun x => hC (Set.mem_univ x))
  have : ((c * (2 ^ (w + 1) * (2 * (2 * w + 1))) : ℕ) : ℝ) < C.size := by
    push_cast at h ⊢; linarith
  exact_mod_cast this

/-! ## Sanity checks (plan M2.0(d), adapted at M2)

`graphAcyclicity` is classical (see the note at its definition), so kernel-`decide`
checks apply to the distinctness side and to the computable label layer only. -/

/-- Smoke test: the label disjointness lemmas at `w = 1`. -/
example : aLabel 1 ⟨0, by norm_num⟩ ≠ bLabel 1 (fun _ => false) :=
  aLabel_ne_bLabel (by norm_num) _ _

/-- Smoke test: a constant input is not distinct (distinctness side, kernel-checked). -/
example : elementDistinctness 2 2 (fun _ => false) = false := by decide

end AcyclicityBound


/-! ## Axiom audit (release gate, M5)

Until M3–M5 land, the affected theorems report `sorryAx` here — that is expected at
milestone 2 and is exactly what the gate exists to catch. The audit passes only if
every list below is exactly {`propext`, `Classical.choice`, `Quot.sound`}. -/

#print axioms AcyclicityBound.acyclicity_lower_bound
#print axioms AcyclicityBound.acyclicity_superlinear
#print axioms AcyclicityBound.acyclicity_complexity
#print axioms AcyclicityBound.acyclicity_deMorgan_complexity
#print axioms CircuitLowerBound.Circuit.subst_eval
