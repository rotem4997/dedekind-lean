#!/bin/bash
# Builds everything up to modulo 302400 on 4 cores and 16 GB. The memory-heavy counts run one at a time (lane A), next to the lattice sums, which
# need little memory (lane B). A plain `lake build Dedekind.Main64` could start several heavy counts at once and run out of memory.
# Run `lake exe cache get` first. The logs go to .lake/log.*
mkdir -p .lake
D=Dedekind.Data.M10mod64
t(){ s=$(date +%s); lake build "$@" > .lake/log.$1 2>&1; r=$?; echo "$1 exit $r $(( $(date +%s) - s ))s"; return $r; }
t Dedekind || exit 1
t Dedekind.Main32 || exit 1
t Dedekind.Split Dedekind.Half Dedekind.FoldLink Dedekind.SylowMod Dedekind.Regen || exit 1
( for i in Hard70 Form75 Form294 Hard79 Hard18; do t $D$i || exit 1; done ) & A=$!
( for i in Form0 Form14; do t $D$i || exit 1; done ) & B=$!
wait $A; a=$?; wait $B; b=$?
[ $a = 0 ] && [ $b = 0 ] || exit 1
t Dedekind.Main64 && t Neg64 && echo done
