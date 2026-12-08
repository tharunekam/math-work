import { readFileSync, writeFileSync } from 'node:fs';

function parsePage(expression) {
  const tokens = expression.trim().match(/0x[0-9a-f]+|<<<|[()]|<|[A-Za-z]+|[0-9]+/g);
  let pos = 0;
  function expect(token) {
    if (tokens[pos++] !== token) throw Error('unexpected archive token before ' + pos);
  }
  function read() {
    const token = tokens[pos++];
    if (/^0x/.test(token)) return ['leaf', token, '0'];
    if (token !== '(') throw Error('expected page or test');
    const op = tokens[pos++];
    let value;
    if (op === 'if') {
      expect('i'); expect('<');
      const cut = tokens[pos++];
      expect('then');
      const left = read();
      expect('else');
      value = ['branch', cut, left, read()];
    } else if (op === 'branch') {
      value = ['branch', tokens[pos++], read(), read()];
    } else if (/^0x/.test(op)) {
      expect('<<<');
      value = ['leaf', op, tokens[pos++]];
    } else {
      throw Error('unsupported page operation ' + op);
    }
    expect(')');
    return value;
  }
  const tree = read();
  if (pos !== tokens.length) throw Error('unused archive tokens');
  return tree;
}

function compactPages(source) {
  const sections = source.split(/(?=^namespace W402\.LongestPath\.Fixed\.P\d\d$)/m);
  if (sections.length !== 20) throw Error('expected 19 graph archives');
  const audits = ['import Init', ''];
  const changed = [];
  for (let k = 1; k < sections.length; k++) {
    const section = sections[k];
    const ns = section.match(/^namespace W402\.LongestPath\.Fixed\.(P\d\d)$/m)[1];
    const data = section.match(/^private def page \((?:_?i) : Nat\) : Nat :=\n  [^\n]+/m)[0];
    const tests = data.match(/\(if i < \d+ then /g) || [];
    let result = data;
    if (tests.length >= 8) {
      const [decl, expr] = data.split('\n');
      result = decl + '\n  let branch (cutoff left right : Nat) := if i < cutoff then left else right\n' +
        expr.replace(/\(if i < (\d+) then /g, '(branch $1 ').replace(/ else /g, ' ');
      if (result.length >= data.length) throw Error('archive expansion at ' + ns);
      sections[k] = section.replace(data, result);
      changed.push({archive: ns, branches: tests.length, bytesSaved: data.length - result.length});
    }
    const oldTree = parsePage(data.split('\n').at(-1));
    const newTree = parsePage(result.split('\n').at(-1));
    if (JSON.stringify(oldTree) !== JSON.stringify(newTree)) throw Error('page lookup changed at ' + ns);
    audits.push('namespace W402.PageLayout.' + ns, '',
      data.replace('private def page', 'private def original'), '',
      result.replace('private def page', 'private def compact'), '',
      'theorem same (i : Nat) : original i = compact i := by rfl', '',
      'end W402.PageLayout.' + ns, '');
  }
  for (let order = 3; order <= 21; order++) {
    audits.push('#print axioms W402.PageLayout.P' + String(order).padStart(2, '0') + '.same');
  }
  return {source: sections.join(''), audit: audits.join('\n') + '\n', changed};
}

const [input, output, verification] = process.argv.slice(2);
if (!input || !output || !verification) throw Error('usage: node compact.mjs INPUT OUTPUT PAGE_THEOREMS');
const result = compactPages(readFileSync(input, 'utf8'));
writeFileSync(output, result.source);
writeFileSync(verification, result.audit);
console.log(JSON.stringify(result.changed, null, 2));
