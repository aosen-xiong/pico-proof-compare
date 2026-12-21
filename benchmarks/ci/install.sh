#!/usr/bin/env bash
set -euo pipefail
dest="$RUNNER_TEMP/pico-$1"
mkdir -p "$dest"
cd "$dest"

download() {
  curl --retry 4 --retry-all-errors -fsSL "$1" -o package
  echo "$2  package" | sha256sum -c -
}
add_bin() {
  local exe
  exe=$(find "$dest" -type f -name "$1" -print -quit)
  test -x "$exe"
  dirname "$exe" >> "$GITHUB_PATH"
}
case "$1" in
  rocq)
    # Official Rocq 9.1.1 amd64 image. Keep container startup outside the timer.
    image=rocq/rocq-prover@sha256:9a1e969649a3cc3c6f310d5be5a842e2187384560337c6c0807aba9f8565efba
    docker run -d --name pico-rocq --entrypoint sleep -v "$GITHUB_WORKSPACE:/src:ro" "$image" infinity
    if ! docker exec pico-rocq python3 --version; then
      docker exec -u root pico-rocq sh -ec 'apt-get update && apt-get install -y python3'
    fi
    docker exec pico-rocq opam switch list
    docker exec pico-rocq opam exec -- rocq --version
    docker exec pico-rocq opam list --installed
    docker exec pico-rocq sh -ec 'mkdir /tmp/pico; cd /tmp/pico; ln -s /src/rocq .; ln -s /src/benchmarks .'
    ;;
  lean)
    download https://github.com/leanprover/elan/releases/download/v4.5.0/elan-x86_64-unknown-linux-gnu.tar.gz \
      797beeb1244d07a6887942f85b32b5c03339c5a69adbb24ffa6ca747eb6bd5e4
    tar -xzf package
    ./elan-init -y --default-toolchain none
    export PATH="$HOME/.elan/bin:$PATH"
    echo "$HOME/.elan/bin" >> "$GITHUB_PATH"
    elan toolchain install "$(cat "$GITHUB_WORKSPACE/lean/lean-toolchain")"
    ;;
  antt)
    rev=3237c1496bb7566637d2bacf51c67d8c984d4e56
    echo "$dest/bin" >> "$GITHUB_PATH"
    if [[ -x bin/antt && -x bin/antt-core ]]; then exit 0; fi
    git init -q
    git fetch --depth=1 https://github.com/anthropics/rattle.git "$rev"
    git checkout -q --detach FETCH_HEAD
    test "$(git rev-parse HEAD)" = "$rev"
    cd antt
    CARGO_PROFILE_DEV_OVERFLOW_CHECKS=true CARGO_PROFILE_DEV_LTO=off \
      cargo +stable build --locked -p antt -p antt-core -j 2
    mkdir -p "$dest/bin"
    install -m755 target/debug/{antt,antt-core} "$dest/bin/"
    ;;
  agda)
    download https://github.com/agda/agda/releases/download/v2.9.0/Agda-v2.9.0-linux.tar.xz \
      a9f9b19dc911b363e97f7f7938ae642d02e814f71d2e1eec5428825f1aede786
    tar -xJf package
    add_bin agda
    ;;
  isabelle)
    download https://isabelle.in.tum.de/website-Isabelle2026/dist/Isabelle2026_linux.tar.gz \
      858c995b32216b3876bf395c3be843147d1f1eee404bc6c958d7534ee335e48d
    tar -xzf package
    echo "$dest/Isabelle2026/bin" >> "$GITHUB_PATH"
    ;;
  dafny)
    download https://github.com/dafny-lang/dafny/releases/download/v4.11.0/dafny-4.11.0-x64-ubuntu-22.04.zip \
      a46a9ff7cdd720f7955854c78e95df13f4cfe6b80691b05f8654fe19e8267179
    unzip -q package
    add_bin dafny
    echo 'z3-solver==4.15.4.0 --hash=sha256:7e103a6f203f505b8b8b8e5c931cc407c95b61556512d4921c1ddc0b3f41b08e' > solver.txt
    python3 -m pip install --only-binary=:all: --require-hashes --target "$dest/solver" -r solver.txt
    "$dest/solver/bin/z3" --version
    echo "$dest/solver/bin" >> "$GITHUB_PATH"
    ;;
  fstar)
    download https://github.com/FStarLang/FStar/releases/download/v2026.12.20/fstar-v2026.12.20-Linux-x86_64.tar.gz \
      332b0cf86a467dc4c1f90ca909fa2cba11f7155ca610d72c96d42329d0e4dcc7
    tar -xzf package
    add_bin fstar.exe
    ;;
  *) exit 2 ;;
esac
