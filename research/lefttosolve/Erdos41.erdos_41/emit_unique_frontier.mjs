#!/usr/bin/env node
// Generate a kernel-replayable closed cubic uniqueness certificate for one row.
// node emit_unique_frontier.mjs DIR MODULE P Q comma-separated-row [leaf-work] [module-work] [lane-depth]
import { mkdirSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const [directory, moduleName, num, den, csv, leafArg='1800', groupArg='12000', laneArg='3'] = process.argv.slice(2);
if (!directory || !/^[A-Z][A-Za-z0-9]*$/.test(moduleName ?? '') || !/^[0-9]+(,[0-9]+)+$/.test(csv ?? '')) {
  throw Error('Expected output directory, Lean module name, numerator, denominator and increasing zero-based row');
}
const [p,q,leafLimit,groupLimit] = [num,den,leafArg,groupArg].map(Number);
const target = csv.split(',').map(Number);
const n = target.length, laneDepth=Number(laneArg);
if(!Number.isSafeInteger(laneDepth) || laneDepth<0 || laneDepth>n) throw Error('Invalid lane depth');
if (![p,q,leafLimit,groupLimit,...target,p*n**3].every(Number.isSafeInteger) ||
    !(p>0 && q>0 && p<q && leafLimit>0 && groupLimit>=leafLimit) ||
    target[0]!==0 || target.some((x,i)=>i>0 && x<=target[i-1])) {
  throw Error('Require an exact safe-integer cubic cap below one and an increasing row starting at zero');
}
const limit = Array.from({length:n+1},(_,i)=>Number(BigInt(p)*BigInt(i)**3n/BigInt(q)));
if (target.some((x,i)=>x>limit[i+1])) throw Error('Target exceeds a coordinate deadline');
const cap = limit[n], top=BigInt(cap), full=limit.map(x=>(1n<<BigInt(x+1))-1n);
const visited = Array(n+1).fill(0), rows=[];
const start = [1n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n];

function step(s,x) {
  const a=BigInt(x), b=top-a;
  const [z00,z01,z02,z10,z11,z12,z20,z21,z22,z30,z31,z32]=s;
  const n01=z01|(z00<<b), n02=z02|(n01<<b), n11=z11|(z10<<b), n12=z12|(n11<<b);
  const n21=z21|(z20<<b), n22=z22|(n21<<b), n31=z31|(z30<<b), n32=z32|(n31<<b);
  const t10=z10|(z00<<a), t11=n11|(n01<<a), t12=n12|(n02<<a);
  const t20=z20|(t10<<a), t21=n21|(t11<<a), t22=n22|(t12<<a);
  return [z00,n01,n02,t10,t11,t12,t20,t21,t22,z30|(t20<<a),n31|(t21<<a),n32|(t22<<a)];
}

const path=[0];
function visit(grid,onPath) {
  const d=path.length;
  visited[d]++;
  let work=1,children=[];
  if (d===n) {
    if (rows.length<2) rows.push([...path]);
  } else {
    const lower=(1n<<BigInt(path.at(-1)+1))-1n;
    let bits=full[d+1]&~lower&~(grid[11]>>(2n*top));
    const twice=grid[10]>>top;
    while (bits) {
      const bit=bits&(-bits);
      bits^=bit;
      const hex=bit.toString(16);
      const x=4*(hex.length-1)+31-Math.clz32(parseInt(hex[0],16));
      if ((twice&(1n<<BigInt(2*x)))!==0n) continue;
      path.push(x);
      const child=visit(step(grid,x),onPath && x===target[d]);
      path.pop();
      work+=child.work;
      children.push(child);
    }
  }
  // A kernel decision can close the whole subtree below this threshold.
  // Only cut vertices and the requested path need stored child lists.
  if (work<=leafLimit && !onPath) children=[];
  return {x:path.at(-1),work,onPath,children};
}
const root=visit(step(start,0),true);
if (visited[n]!==1 || rows[0]?.join(',')!==csv) throw Error('Closed frontier does not consist of exactly the supplied row');

mkdirSync(directory,{recursive:true});
const space='Erdos41.'+moduleName+'Proof', deadline='(fun i => '+p+'*i^3/'+q+')';
const phases=[], profile={n,p,q,cap,target,visited,states:root.work,leafLimit,groupLimit,laneDepth,phases};
const modules=[], rootImports=[];
const declName=(row,onPath)=>(onPath?'next_':'off_')+row.join('_');
const list=row=>'['+row.join(',')+']';
const witnessName='certificate';

function emitFile(name,imports,body,last) {
  const headers=[...new Set(['FrontierCachedSplit','FrontierUniquePath',...imports])].map(x=>'public import '+x).join('\n');
  const src='module\nprelude\n'+headers+'\n\n@[expose] public section\nnamespace '+space+'\n'+
    'set_option maxRecDepth 65536\nset_option maxHeartbeats 1200000000\n'+
    'set_option exponentiation.threshold 65536\nset_option Elab.async false\n\n'+
    body.join('\n\n')+'\n\nend '+space+'\n'+[last].flat().map(t=>'#print axioms '+space+'.'+t).join('\n')+'\n';
  writeFileSync(join(directory,name+'.lean'),src);
  modules.push(name);
}
function makePhase(label) {
  const emitted=[]; let body=[],cost=0,last='';
  function flush() {
    if (!body.length) return;
    const name=moduleName+label+'Part'+emitted.length;
    emitFile(name,emitted.length?[emitted.at(-1)]:[],body,last);
    emitted.push(name);body=[];cost=0;
  }
  return {
    append(decl,text,weight) {
      if (body.length && cost+weight>groupLimit) flush();
      body.push(text);last=decl;cost+=weight;
    },
    close(){flush();phases.push({lane:label,modules:emitted});return emitted.at(-1);}
  };
}
function prove(node,row,phase,skipped) {
  const d=row.length,k=n-d,rev=list([...row].reverse()),name=declName(row,node.onPath);
  if (node.onPath && !k) return;
  const typ=node.onPath?'FrontierUniquePath.alternatives '+cap+' '+deadline+' '+(k-1)+' '+d+' '+rev+' '+target[d]:
    'FrontierCachedSearch.run '+cap+' '+deadline+' '+k+' '+d+' '+rev;
  const heading='theorem '+name+' : '+typ+'=true := by\n';
  if (!node.onPath && node.work<=leafLimit) {
    phase.append(name,heading+'  decide +kernel',node.work);
    return;
  }
  for(const child of node.children) {
    const next=[...row,child.x];
    if (!skipped.has(next.join('_'))) prove(child,next,phase,skipped);
  }
  const dead=node.children.filter(c=>!c.onPath), kids=list(dead.map(c=>c.x));
  const split=node.onPath?'FrontierUniquePath.of_children '+cap+' '+deadline+' '+(k-1)+' '+d+' '+rev+' '+kids+
    ' '+target[d]+' (by decide +kernel)':'FrontierCachedSplit.children '+cap+' '+deadline+' '+(k-1)+' '+
    d+' '+rev+' '+kids+' (by decide) (by decide) (by decide +kernel)';
  const terms=[heading+'  apply '+split];
  if (!dead.length) terms.push('  rfl');
  else {
    terms.push('  apply List.all_eq_true.mpr','  intro x hx','  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx');
    terms.push('  rcases hx with '+dead.map(()=>'rfl').join(' | '));
    for(const c of dead) terms.push('  next => exact '+declName([...row,c.x],false));
  }
  phase.append(name,terms.join('\n'),Math.max(1,dead.length));
}
const skipped=new Set();
function isolate(node,row) {
  if (laneDepth>0 && row.length===laneDepth && node.work>leafLimit) {
    const stage=makePhase('Lane'+row.slice(1).join('Z'));
    prove(node,row,stage,new Set());
    const last=stage.close();
    if(last)rootImports.push(last);
    skipped.add(row.join('_'));
    return;
  }
  if (row.length<laneDepth) for(const child of node.children) isolate(child,[...row,child.x]);
}
isolate(root,[0]);
const main=[];
prove(root,[0],{append(_,s){main.push(s)}},skipped);
const nodes=target.slice(1).map((_,i)=>declName(target.slice(0,i+1),true));
main.push('theorem '+witnessName+' : FrontierUniquePath.Check '+cap+' '+deadline+' 1 [0] '+list(target.slice(1))+
  ' :=\n  ⟨'+[...nodes,'trivial'].join(',')+'⟩');
const qString=String(q), pString=String(p);
main.push('def row : List Nat := '+list(target));
main.push('theorem unique (f : Fin '+n+' → Nat) (strict : ∀i j,i<j → f i<f j)\n'+
  '    (valid : PrefixTransplant.B3 (fun a => ∃i,f i=a))\n'+
  '    (caps : ∀i,'+qString+'*f i≤'+pString+'*(i.val+1)^3) : List.ofFn f=row := by\n'+
  '  have first : '+qString+'*f 0≤'+pString+' := caps 0\n'+
  '  have lim (i : Fin '+n+') : f i≤'+pString+'*(i.val+1)^3/'+qString+' := by\n'+
  '    apply (Nat.le_div_iff_mul_le (by decide : 0<'+qString+')).mpr\n'+
  '    simpa only [Nat.mul_comm '+qString+'] using caps i\n'+
  '  exact FrontierUniquePath.indexed '+cap+' '+deadline+' '+(n-1)+' _ rfl certificate (by decide) f (by omega) strict valid lim');
const binding=target.findIndex((x,i)=>BigInt(q)*BigInt(x)===BigInt(p)*BigInt(i+1)**3n);
const audited=[witnessName,'unique'];
if(binding>=0) {
  rootImports.push('GlobalCubicRigidity');
  const type='GlobalCubicCertificate.Attains row '+n+' '+pString+' '+qString+' '+binding;
  main.push('theorem attained : '+type+' :=\n'+
    '  ⟨by decide,by decide,SortedTripleMask.b3_of_pass _ (by decide +kernel),by decide,by decide,by decide⟩');
  main.push('theorem sharp : (∀f : Fin '+n+' → Nat, (∀i j,i<j → f i<f j) →\n'+
    '    PrefixTransplant.B3 (fun a => ∃i,f i=a) → ∃i,'+pString+'*(i.val+1)^3≤'+qString+'*f i) ∧\n'+
    '    '+type+' := ⟨GlobalCubicRigidity.lower_of_unique attained unique,attained⟩');
  main.push('theorem optimizer : FrontierMinimax.numerator '+qString+' '+n+'='+pString+' :=\n'+
    '  GlobalCubicRigidity.exact_of_unique (by decide) attained unique');
  audited.push('attained','sharp','optimizer');
}
emitFile(moduleName,rootImports,main,audited);
writeFileSync(join(directory,moduleName+'.frontier.json'),JSON.stringify({...profile,modules},null,2)+'\n');
console.log(JSON.stringify({module:moduleName,states:root.work,modules:modules.length,lanes:phases.length}));
