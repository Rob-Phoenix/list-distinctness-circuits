FROM mcr.microsoft.com/devcontainers/base:ubuntu-24.04
ENV ELAN_HOME=/usr/local/elan
ENV PATH=/usr/local/elan/bin:/usr/local/bin:$PATH
RUN apt-get update && apt-get install -y --no-install-recommends ca-certificates curl git unzip && rm -rf /var/lib/apt/lists/*
RUN curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh -s -- -y --no-modify-path
RUN ln -sf /usr/local/elan/bin/elan /usr/local/bin/elan && ln -sf /usr/local/elan/bin/lake /usr/local/bin/lake && ln -sf /usr/local/elan/bin/lean /usr/local/bin/lean
RUN elan toolchain install leanprover/lean4:v4.34.1 && elan default leanprover/lean4:v4.34.1 && chmod -R a+rX /usr/local/elan && elan --version && lake --version && lean --version
