/** Render pure Lean definitions directly from the committed exact-cover tape. */
export const nameForNodes = i => 'TripleNodes' + String(i).padStart(2, '0');

export function nodeModule(group, rows) {
  const name = nameForNodes(group);
  const definitions = [];
  for (let i = 0; i < rows.length; i += 256) {
    const body = rows.slice(i, i + 256).map(([pivot, ...children]) =>
      '(' + pivot + ',[' + children.join(',') + '])').join(',\n');
    definitions.push('set_option maxRecDepth 30000 in\ndef ' + name + 'Part' +
      i / 256 + ' : Array Node := #[\n' + body + ']\n');
  }
  const choices = definitions.map((_, i) =>
    '  | ' + i + ' => (' + name + 'Part' + i + '[i%256]?).getD (289,[])');
  return 'import CornerSearch\nnamespace PentominoTripleTable\nopen PentominoCornerSearch (Node)\n\n' +
    definitions.join('\n') + '\ndef ' + name + 'Lookup (i : Nat) : Node :=\n  match i/256 with\n' +
    choices.join('\n') + '\n  | _ => (289,[])\n\nend PentominoTripleTable\n';
}

export function rootsModule(first, profiles, shallow) {
  const pairs = new Set(shallow.map(ps => ps.map(([x,y]) => 9*x+y).join(',')));
  const out = ['import Std','namespace PentominoTripleTable'];
  for (let a = first; a < first + profiles.length; a++) {
    const input = profiles[a-first];
    const row = [], flags = [];
    let offset = 0;
    for(let b=0; b<81; b++) {
      const count = b<=a ? 0 : 80-b + (pairs.has(a+','+b) ? 144 : 0);
      const local = input.slice(offset,offset+count);
      offset += count;
      row.push('#['+local.map(x=>x+1).join(',')+']');
      let mask = 0n;
      for (let i=0; i<local.length; i++) if(local[i]===-1) {
        const k = i<80-b ? b+1+i : 81+i-(80-b);
        mask |= 1n << BigInt(k);
      }
      flags.push('0x'+mask.toString(16));
    }
    if(offset!==input.length) throw Error('wrong replay row for '+a);
    out.push('\nset_option maxRecDepth 20000 in\ndef roots'+a+' : Array (Array Nat) := #[\n'+row.join(',\n')+']',
      '\ndef flags'+a+' : Array Nat := #['+flags.join(',')+']');
  }
  return out.join('\n')+'\n\nend PentominoTripleTable\n';
}

export function renderInterface(count) {
  const pages = Array.from({length:Math.ceil(count/8192)},(_,i)=>nameForNodes(i));
  const inds = Array.from({length:81},(_,i)=>i);
  const roots = Array.from({length:9},(_,i)=>'TripleRoots'+i);
  const outer = Array.from({length:225},(_,i)=>i).filter(p=>Math.floor(p/15)>=9||p%15>=9);
  return [...pages,...roots,'NinePairAll'].map(n=>'import '+n).join('\n')+
    '\nnamespace PentominoTripleTable\nopen PentominoCornerSearch (Node)\nopen PentominoDirectDouble (ways)\n'+
    '\ndef node (i : Nat) : Node :=\n  match i/8192 with\n'+
    pages.map((n,i)=>'  | '+i+' => '+n+'Lookup (i%8192)').join('\n')+'\n  | _ => (289,[])\n'+
    '\ndef byFirst (a : Nat) : Array (Array Nat) :=\n  match a with\n'+
    inds.map(i=>'  | '+i+' => roots'+i).join('\n')+'\n  | _ => #[]\n'+
    '\ndef flags (a : Nat) : Array Nat :=\n  match a with\n'+
    inds.map(i=>'  | '+i+' => flags'+i).join('\n')+'\n  | _ => #[]\n'+
    '\ndef outer : Array Nat := #['+outer.join(',')+']\n'+
    '\ndef extra (k : Nat) :=\n  if k<81 then PentominoDirectDouble.point k else\n'+
    '    let z := (outer[k-81]?).getD 0\n    17*(z/15)+z%15\n'+
    '\ndef marked (a b k : Nat) := PentominoDirectDouble.marked a b ||| 2^(extra k)\n'+
    '\ndef third (b : Nat) (annulus : Bool) :=\n  (List.range (80-b)).map (fun x=>b+1+x) ++\n'+
    '  (if annulus then (List.range 144).map (fun z=>81+z) else [])\n'+
    '\ndef rank (b k : Nat) := if k<81 then k-(b+1) else (80-b)+(k-81)\n'+
    '\ndef root (a b k : Nat) :=\n  let row := ((byFirst a)[b]?).getD #[]\n  (row[rank b k]?).getD 0-1\n'+
    '\ndef accepted (a b k : Nat) := (((flags a)[b]?).getD 0).testBit k\n'+
    '\ndef valid (a b k : Nat) :=\n  accepted a b k || PentominoCornerSearch.check PentominoDirectDouble.core ways node 53\n'+
    '    (root a b k) (marked a b k)\n'+
    '\ndef pair (a b : Nat) :=\n  decide (b≤a) || (third b (PentominoNinePairTable.accepted a b)).all (valid a b)\n'+
    '\nend PentominoTripleTable\n';
}

if (typeof process!=='undefined' && process.argv[1]?.endsWith('render-triples.mjs')) {
  const {readFileSync,writeFileSync,mkdirSync}=await import('node:fs');
  const {join}=await import('node:path');
  const [dir,pairPath,dest]=process.argv.slice(2);
  const read=p=>JSON.parse(readFileSync(p,'utf8'));
  const meta=read(join(dir,'manifest.json')), table=read(pairPath).nine_feasible_pairs;
  const nodes=[];
  for(let i=0;nodes.length<meta.unique_nodes;i++) nodes.push(...read(join(dir,'nodes'+String(i).padStart(2,'0')+'.json')));
  if(nodes.length!==meta.unique_nodes) throw Error('wrong node count');
  mkdirSync(dest,{recursive:true});
  for(let i=0;i<nodes.length;i+=8192)writeFileSync(join(dest,nameForNodes(i/8192)+'.lean'),nodeModule(i/8192,nodes.slice(i,i+8192)));
  for(let i=0;i<9;i++)writeFileSync(join(dest,'TripleRoots'+i+'.lean'),rootsModule(9*i,read(join(dir,'roots'+String(i).padStart(2,'0')+'.json')),table));
  writeFileSync(join(dest,'TripleData.lean'),renderInterface(nodes.length));
}
