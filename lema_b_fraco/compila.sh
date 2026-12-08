#!/usr/bin/env bash
# Requires Lean 4.36.0 and Google DeepMind PaperLib v4.36.0 (commit 73c76b4) in PAPERLIB_DIR.
set -euo pipefail
SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PAPERLIB_DIR="${PAPERLIB_DIR:-$HOME/gemeos_paperlib}"
export PATH="$HOME/.elan/bin:$PATH"
cd "$PAPERLIB_DIR"
lake build PaperLib.NumberTheory.Sieve.FundamentalLemma \
  PaperLib.NumberTheory.Sieve.AdmissibleBetaSieve \
  PaperLib.NumberTheory.Sieve.RosserIwaniec \
  PaperLib.NumberTheory.Sieve.FullBombieriVinogradov \
  PaperLib.NumberTheory.EulerProduct.HarmonicInterval \
  PaperLib.NumberTheory.Sieve.LinearSieveFunctions
lake env lean "$SCRIPT_DIR/LemaBFraco.lean"
lake env lean "$SCRIPT_DIR/LemaBMeio.lean"