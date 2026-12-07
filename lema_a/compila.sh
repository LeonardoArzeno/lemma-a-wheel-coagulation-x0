#!/bin/bash
# Uso: bash compila.sh NomeDoModulo   (compila lema_a/NomeDoModulo.lean e grava o .olean em lema_a/modulos)
D="C:/Users/Leo/Desktop/rieman/lema_a"
cd /c/Users/Leo/Desktop/Gilbreath
export LEAN_PATH="$D/modulos"
t0=$(date +%s)
lake env lean --root="$D" -o "$D/modulos/$1.olean" "$D/$1.lean" > "$D/log_$1.txt" 2>&1
rc=$?
echo "$1 rc=$rc tempo=$(( $(date +%s) - t0 ))s"
head -c 6000 "$D/log_$1.txt"
