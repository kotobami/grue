#!/bin/zsh
# Lean 版の計算(Grue.analyze)と、著者の計算ツールの結果を突き合わせる。何も指定しなければ、修正版(tool_修正版.zip)を調べる。
# 使い方(macOS): このプロジェクトのフォルダで   zsh crosscheck/run.sh [調べる zip の場所]
# 1分ほどかかる。ネットワークは使わない。
# 修正版は、すべて一致する。もとの tool.zip を指定すると unit の組でだけ食い違う。その原因は、第6部 `unit_meets_ordinary_case` に書いた。
set -u
export PATH="$HOME/.elan/bin:$PATH"   # Lean の置き場所
here=${0:A:h}; proj=${here:h}; tool=${1:-$proj/../tool_修正版.zip}
jsc=/System/Library/Frameworks/JavaScriptCore.framework/Versions/Current/Helpers/jsc
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
unzip -q "$tool" -d "$tmp/tool" || exit 1
cp "$here/compare.js" "$tmp/"   # jsc は日本語を含む場所のファイルを開けない
cd "$proj" && lake build > "$tmp/build.log" 2>&1 || { cat "$tmp/build.log"; exit 1; }

check() {  # 名前 種類 件数 乱数の種
  "$jsc" "$tmp/compare.js" -- "$tmp/tool/assets" $2 $3 $4 > "$tmp/$1.lean" &&
    lake env lean "$tmp/$1.lean" > "$tmp/$1.txt" 2>&1 || echo "ERROR $1" >> "$tmp/$1.txt"
}
check builtin builtin 0 0 &
for i in 1 2 3 4; do check random$i random 300 $((1000003 * i)) & done; wait
for i in 1 2 3 4; do check shared$i shared 200 $((7000003 * i)) & done; wait
for i in 1 2 3 4; do check unit$i unit 100 $((9000011 * i)) & done; wait

count() { cat "$tmp"/$1*.txt | grep -ciE "$2" }
for k in builtin random shared unit; do
  echo "$k: 一致 $(count $k '^OK ') 件 / 不一致 $(count $k '^DIFF ') 件 / エラー $(count $k 'error') 件"
done
grep -h -A2 -e '^DIFF ' -e 'error' "$tmp"/*.txt | head -30
