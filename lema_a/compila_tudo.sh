#!/bin/bash
# Compila os seis módulos do Lema A em ordem, do zero, numa pasta de saída nova.
D="C:/Users/Leo/Desktop/rieman/lema_a"
OUT="${1:-$D/modulos}"
mkdir -p "$OUT"
cd /c/Users/Leo/Desktop/Gilbreath
export LEAN_PATH="$OUT"
for m in LemaARoda LemaACRT LemaAMoeda LemaAVariancia LemaAPrimos LemaA; do
  t0=$(date +%s)
  lake env lean --root="$D" -o "$OUT/$m.olean" "$D/$m.lean" > "$D/log_$m.txt" 2>&1
  rc=$?
  echo "$m rc=$rc tempo=$(( $(date +%s) - t0 ))s linhas=$(wc -l < "$D/$m.lean")"
  cat "$D/log_$m.txt"
  [ $rc -ne 0 ] && exit $rc
done
echo FIM
