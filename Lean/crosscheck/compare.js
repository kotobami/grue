// 著者の計算ツール(assets/logic.js, engine.js, data.js)を動かし、その結果を「期待値」として書き込んだ
// Lean ファイルを出力する。Lean 側では、同じ入力を Grue.analyze で計算して突き合わせる。
// 使い方: jsc compare.js -- <assets の場所> builtin|random|shared|unit <件数> <乱数の種>
//   builtin: ツールに付属する例題のすべて
//   random : でたらめに作った前件・後件・𝒜・Σ⁺
//   shared : 𝒜 に定義的同値を必ず入れて、共記・合記・△ が起こりやすくしたもの
//   unit   : 「単位」と、ふつうの場合とが、前件の下で同じ式になりやすくしたもの(もとの tool.zip は、ここでだけ誤る)
var window = globalThis, DIR = arguments[0], MODE = arguments[1], N = +arguments[2], seed = +arguments[3];
var failedAsserts = 0; if (typeof console === 'undefined') globalThis.console = {};
console.assert = function (c) { if (!c) failedAsserts++; };
load(DIR + '/logic.js'); load(DIR + '/engine.js'); load(DIR + '/data.js');
var L = window.Logic, E = window.Engine;

// 乱数(mulberry32)
function rnd() { seed = (seed + 0x6D2B79F5) | 0; var t = Math.imul(seed ^ (seed >>> 15), 1 | seed);
  t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; }
function ri(n) { return Math.floor(rnd() * n); }
function one(a) { return a[ri(a.length)]; }
var AT = ['a', 'b', 'c', 'd', 'e'];
function rlit(n) { return (rnd() < 0.4 ? '¬' : '') + AT[ri(n)]; }
function rcube(n) { var k = 1 + ri(3), o = []; while (k--) o.push(rlit(n)); return '(' + o.join('∧') + ')'; }
function rdnf(n) { var k = 1 + ri(3), o = []; while (k--) o.push(rcube(n)); return o.join('∨'); }
function rctx(n) { return one([rlit(n) + '→' + rlit(n), rlit(n) + '↔(' + rlit(n) + '∨' + rlit(n) + ')',
  '¬(' + rlit(n) + '∧' + rlit(n) + ')', rlit(n) + '↔(' + rlit(n) + '∧' + rlit(n) + ')']); }
function rsig(n) { return one(['(' + rlit(n) + ')⁺', '¬((' + rlit(n) + ')⁺)', '(' + rlit(n) + '∨' + rlit(n) + ')⁺']); }
function many(k, f) { var o = []; for (var i = ri(k); i > 0; i--) o.push(f()); return o; }
function randomInput() { var n = 3 + ri(3); return { ante: rdnf(n), cons: rdnf(n),
  c1: many(3, function () { return rctx(n); }), c2: many(3, function () { return rsig(n); }) }; }
function sharedInput() {
  var n = 4, l = rlit(n), t = one([
    { c1: ['a↔(b∧c)'], f: ['a∨(b∧c)', 'a∧b∧c', '(a∧d)∨(b∧c∧d)', 'a∨(b∧c)∨d', '(a∧b∧c)∨(d∧' + l + ')'] },
    { c1: ['a↔(b∨c)'], f: ['a∨b∨c', 'a∨b∨c∨d', '(a∧d)∨(b∧d)∨(c∧d)', 'a∨(b∧' + l + ')∨c'] },
    { c1: ['a→(d∨(b∧c))', '(b∧c)→(d∨a)', 'a→c'], f: ['d∨a∨(b∧c)'] },
    { c1: ['a↔b'], f: ['a∨b', '(a∧c)∨(b∧d)', 'a∨b∨' + l, 'a∧b∧' + l] }]);
  var x = { ante: rnd() < 0.5 ? 'e' : rdnf(n), cons: one(t.f), c1: t.c1.concat(many(2, function () { return rctx(n); })),
    c2: many(3, function () { return rsig(n); }) };
  if (rnd() < 0.25) { x.ante = x.cons; x.cons = rdnf(n); }
  return x; }

function unitInput() {
  var R = one(['(c∧d)', '(c∧¬d)', '(c∧d∧e)', 'd']), ds = [R, '(a∧y)', '(b∧c)', '(a∧b∧w)'];
  if (rnd() < 0.3) ds.push(rcube(5));
  for (var i = ds.length - 1; i > 0; i--) { var j = ri(i + 1), t = ds[i]; ds[i] = ds[j]; ds[j] = t; }   // 書く順番を入れ替える
  return { ante: one(['y∧w', '(y∧w)∨e']), cons: ds.join('∨'),
    c1: ['¬' + R + '→((a∧y)↔(b∧c))'].concat(many(2, function () { return rctx(5); })), c2: many(2, function () { return rsig(5); }) }; }

// Lean の式として書き出す
function lit(l) { return (l.neg ? '.neg ' : '.pos ') + l.a; }
function cube(c) { return '[' + c.map(lit).join(', ') + ']'; }
function dnf(d) { return '[' + d.map(cube).join(', ') + ']'; }
function form(n, idx) { switch (n.k) {
    case 'atom': return 'v ' + idx[n.v]; case 'top': return 'true'; case 'bot': return 'false';
    case '¬': return '!(' + form(n.s, idx) + ')';
    case '∧': return '((' + form(n.l, idx) + ') && (' + form(n.r, idx) + '))';
    case '∨': return '((' + form(n.l, idx) + ') || (' + form(n.r, idx) + '))';
    case '→': return '(!(' + form(n.l, idx) + ') || (' + form(n.r, idx) + '))';
    case '↔': return '((' + form(n.l, idx) + ') == (' + form(n.r, idx) + '))'; } throw new Error(n.k); }
function emit(title, x, r) {
  var a = L.parse(x.ante), c = L.parse(x.cons), A1 = x.c1.map(L.parse), S1 = x.c2.map(L.parseSigma), names = [], idx = {};
  [a, c].concat(A1, S1.map(function (q) { return q.ast; })).forEach(function (t) { L.atomsOf(t, names); });
  names.forEach(function (v, i) { idx[v] = i; });
  function cells(t) { return dnf(E._internal.distribute(t, idx).paths.map(function (e) { return e.lits; })); }
  var exp = r.ok ? r.verdict.branches.map(function (b) {
    return '(' + dnf(b.ante.names) + ', [' + b.cons.map(function (t) { return dnf(t.names); }).join(', ') + '])'; }) : [];
  print('#eval check ' + JSON.stringify(title) + ' (analyze (A := Fin ' + names.length + ') (fun v => ' +
    (A1.map(function (t) { return form(t, idx); }).join(' && ') || 'true') + ')\n  [' +
    S1.map(function (t) { return (t.kind === 'conf' ? '.est' : '.notEst') + ' (fun v => ' + form(t.ast, idx) + ')'; }).join(', ') +
    ']\n  ' + cells(a) + '\n  ' + cells(c) + ')\n  [' + exp.join(', ') + ']'); }

print('import Grue\nopen Grue\nset_option linter.unusedVariables false\n' +
  'instance (n : Nat) : Atoms (Fin n) := ⟨List.finRange n, List.mem_finRange⟩\n' +
  '/-- 並びと重複を問わない比較 -/\n' +
  'def eqv {α : Type} (r : α → α → Bool) (a b : List α) : Bool :=\n' +
  '  a.length == b.length && a.all (fun x => b.any (r x)) && b.all (fun x => a.any (r x))\n' +
  'def check {n : Nat} (t : String) (got exp : List (List (CaseL (Fin n)) × List (List (CaseL (Fin n))))) : IO Unit :=\n' +
  '  if eqv (fun x y => eqv sameCase x.1 y.1 && eqv (eqv sameCase) x.2 y.2) got exp then IO.println s!"OK   {t}"\n' +
  '  else IO.println s!"DIFF {t}\\n  Lean {repr got}\\n  tool {repr exp}"');
if (MODE === 'builtin') window.PA.data.EXAMPLES.forEach(function (g) { g.items.forEach(function (x) { emit(x.t, x, E.analyze(x)); }); });
else for (var seen = {}, made = 0; made < N;) {
  var x = MODE === 'shared' ? sharedInput() : MODE === 'unit' ? unitInput() : randomInput(), key = JSON.stringify(x), r;
  if (seen[key]) continue; seen[key] = true;               // 同じ入力は二度数えない
  try { r = E.analyze(x); } catch (e) { continue; }         // ツールが受け付けない入力(𝒜 や Σ⁺ の矛盾など)
  made++; emit('φ=' + x.ante + ' ψ=' + x.cons + ' A={' + x.c1.join('; ') + '} S={' + x.c2.join('; ') + '}', x, r); }
if (failedAsserts) print('#eval IO.println "DIFF ツール側の表明が ' + failedAsserts + ' 件失敗"');
