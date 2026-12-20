#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
root="${ANTT_ROOT:-../rattle/antt}"
bin="$root/target/release"
if [[ -z "${ANTT_ROOT:-}" && "$(uname -s)-$(uname -m)" == Linux-x86_64 && -x ../antt-checker-linux-x86_64/antt && -x ../antt-checker-linux-x86_64/antt-core ]]; then
  bin=../antt-checker-linux-x86_64
elif [[ ! -x "$bin/antt" && -x "$root/target/debug/antt" ]]; then
  bin="$root/target/debug"
fi
ANTT_BIN="${ANTT_BIN:-$bin/antt}"
ANTT_CORE="${ANTT_CORE:-$bin/antt-core}"
if [[ "${1:-}" == --quick ]]; then
  shift
  exec "$ANTT_BIN" check "${1:-src}"
fi
ANTT_CACHE_DIR="$(mktemp -d)"
export ANTT_CACHE_DIR
trap 'rm -rf "$ANTT_CACHE_DIR"' EXIT
"$ANTT_BIN" check src
"$ANTT_CORE" --allow-native-ext nat --kernel both "$ANTT_CACHE_DIR"
