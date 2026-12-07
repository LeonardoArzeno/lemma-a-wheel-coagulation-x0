#!/bin/bash
# Compila CoagulacaoX0.lean e grava o .olean em lema_b_coagulacao/modulos
D="C:/Users/Leo/Desktop/rieman/lema_b_coagulacao"
cd /c/Users/Leo/Desktop/Gilbreath
export LEAN_PATH="$D/modulos"
t0=$(date +%s)
lake env lean --root="$D" -o "$D/modulos/CoagulacaoX0.olean" "$D/CoagulacaoX0.lean" > "$D/log_CoagulacaoX0.txt" 2>&1
rc=$?
echo "CoagulacaoX0 rc=$rc tempo=$(( $(date +%s) - t0 ))s"
head -c 6000 "$D/log_CoagulacaoX0.txt"
