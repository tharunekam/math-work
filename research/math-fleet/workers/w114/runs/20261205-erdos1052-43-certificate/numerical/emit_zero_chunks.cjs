"use strict";

const smallPrimes=[];
for(let p=3;p<=499;p+=2)if(smallPrimes.every(d=>p%d!==0))smallPrimes.push(p);
const cache=new Map();
function fermat(b,e,n) {
  let r=1n;
  while(e){if(e&1n)r=r*b%n;b=b*b%n;e>>=1n}
  return r;
}
function comp(q) {
  if(cache.has(q))return cache.get(q);
  const c=q<=1n || (q>499n && smallPrimes.some(d=>q%BigInt(d)===0n)) ||
    (q<2n**128n && ((q>2n&&fermat(2n,q-1n,q)!==1n)||(q>3n&&fermat(3n,q-1n,q)!==1n)));
  cache.set(q,c);return c;
}
const sorted=xs=>[...xs].sort((a,b)=>BigInt(a)<BigInt(b)?-1:BigInt(a)>BigInt(b)?1:0);
const jsonN=n=>n<=BigInt(Number.MAX_SAFE_INTEGER)?Number(n):String(n);
const key=s=>[s.l,s.b,s.c,s.D,...sorted(s.xs)].join('_');
function decode(text, root){
  const todo=[root],dict=new Map(), roots=[];
  for(const line of text.trim().split('\n')){
    const st=todo.pop();if(!st)throw Error('extra certificate line');
    const w=JSON.parse(line), children=[];
    if(w!==0)for(const [k,j,mask] of w[6]){
      const factors=st.xs.filter((_,i)=> (mask & (2**i)));
      const y=factors.reduce((p,f)=>p*BigInt(f),(1n<<BigInt(k))*(3n**BigInt(j)))-1n;
      const kid={l:st.l-1,b:jsonN(y),c:st.c-j,D:String(BigInt(st.D)<<BigInt(k)),
        xs:sorted([...st.xs.filter((_,i)=> !(mask & (2**i))),jsonN(y)])};
      children.push(kid);
      if(st.c>0&&kid.c===0) roots.push(kid);
    }
    if(dict.has(key(st)))throw Error("repeated row");
    dict.set(key(st),{st,w,children});
    todo.push(...children);
  }
  if(todo.length)throw Error("incomplete certificate");
  return {dict,roots};
}
function orderedChildren(st,z0) {
  const b=BigInt(st.b),z=BigInt(z0),xs=st.xs;
  const found=[];
  function visit(i,p,vs){
    if(i===xs.length){
      for(let v=2n*p,k=1;v-1n<z;v*=2n,++k){
        const y=v-1n;
        if(y>b&&y!==23n&&y!==137n&&y!==547n&&!comp(y)){
          found.push({l:st.l-1,b:jsonN(y),c:0,D:String(BigInt(st.D)<<BigInt(k)),xs:[jsonN(y),...vs]});
        }
      }
      return;
    }
    visit(i+1,p,[xs[i],...vs]);
    const fp=p*BigInt(xs[i]);
    if(2n*fp-1n<z)visit(i+1,fp,vs);
  }
  visit(0,1n,[]);
  return found.reverse();
}

function validateNode(st,w){
  if(w===0)return 6n*st.xs.reduce((p,f)=>p*BigInt(f),1n)<=BigInt(st.D);
  const [zn,hn,e,mn,rate,costs]=w,z=BigInt(zn),H=BigInt(hn),M=BigInt(mn);
  const sortedXs=sorted(st.xs),a=st.xs.map(f=>BigInt(costs[sortedXs.indexOf(f)]));
  let fail=null;
  function visit(i,p,s){
    if(i===a.length){
      let q=6n*p-1n;
      if(q>=BigInt(st.b)+1n&&q<=H&&q%2097152n===1n&&!comp(q))fail=[q.toString(),'residue'];
      if(p===1n)return;
      for(let v=2n*p;v-1n<=H;v*=2n){
        q=v-1n;if(q<z)continue;if(2n*M<=s*(q-1n))break;
        if(!comp(q)){fail=[q.toString(),'charge'];break;}
      }
      return;
    }
    visit(i+1,p,s);
    const fp=p*BigInt(st.xs[i]);
    if(2n*fp-1n<=H)visit(i+1,fp,s+a[i]);
  }
  visit(0,1n,0n);return fail===null?true:fail;
}
function emitZeroChunks(dictionary, roots, capacity=190) {
  const proofs=[], outRoots=[];
  const list = xs => '['+xs.join(',')+']';
  const args = s => [s.l,s.b,s.D,list(s.xs)].join(' ');
  const asState = s => '('+[s.l,s.b,s.D,list(s.xs)].join(',')+')';
  function makeProof(tree) {
    const refs=[];
    function emit(t) {
      if(t.ref!==undefined){const i=refs.length;refs.push(t.ref);return 'C '+i;}
      if(t.w===0)return 'B';
      const [z,H,e,M,rate,cost]=t.w;
      const floor=(2n*BigInt(M)+BigInt(H)-2n)/(BigInt(H)-1n);
      const sx=sorted(t.st.xs);
      const ds=t.st.xs.map(f=>String(BigInt(cost[sx.indexOf(f)])-floor));
      const args=[z,H,BigInt(M).toString(2).length-1,list(ds)].join(' ');
      return t.kids.length?'N '+args+' '+list(t.kids.map(emit)):'L '+args;
    }
    const expression=emit(tree), id=proofs.length;
    const lines=['private def s'+id+' : State := '+asState(tree.st),
      'private def c'+id+' : Cert := '+expression,
      'private theorem v'+id+' : Valid '+args(tree.st)+' := by'];
    if(!refs.length)
      lines.push('  exact checkTree_sound (cuts := []) (by simp) c'+id+' _ _ _ _ (by decide +kernel)');
    else {
      const cutlist=list(refs.map(i=>'s'+i));
      lines.push('  have hc : ∀ s ∈ ('+cutlist+' : List State), Valid s.1 s.2.1 s.2.2.1 s.2.2.2 := by',
        '    intro s hs','    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs');
      if(refs.length===1)lines.push('    subst s','    exact v'+refs[0]);
      else {lines.push('    rcases hs with '+refs.map(()=> 'rfl').join(' | '));for(const r of refs)lines.push('    · exact v'+r);}
      lines.push('  exact checkTree_sound hc c'+id+' _ _ _ _ (by decide +kernel)');
    }
    proofs.push({st:tree.st,lines,refs,size:tree.size});
    return {st:tree.st,ref:id,size:0};
  }
  function build(st,force) {
    const row=dictionary.get(key(st));
    if(!row)throw Error('numerical tree missing '+key(st));
    const w=row.w;
    if(validateNode(st,w)!==true)throw Error('arithmetic check failed '+key(st));
    const children=w===0?[]:orderedChildren(st,w[0]);
    if(children.length!==row.children.length)throw Error('unexpected degree '+key(st));
    const kids=children.map(t=>build(t,false)), size=1+kids.reduce((z,c)=>z+c.size,0);
    const tree={st,w,kids,size};
    return force||size>=capacity?makeProof(tree):tree;
  }
  for(const s of roots)outRoots.push(build(s,true).ref);
  function render(end, publicRoots) {
    const lines=['import MathFleet.W114.ZeroThree','','namespace MathFleet.W114.ZeroThree.Branch61',
      'open MathFleet.W114.ZeroThree','set_option maxRecDepth 32768','set_option maxHeartbeats 10000000',
      'private abbrev B := Cert.base','private abbrev C := Cert.cut',
      'private abbrev L := Cert.leaf','private abbrev N := Cert.node',''];
    for(const p of proofs.slice(0,end))lines.push(...p.lines,'');
    for(const i of publicRoots){
      const st=proofs[i].st, fs='{'+st.xs.join(',')+'}';
      lines.push('theorem closed_'+key(st)+' : MathFleet.W114.Derives '+[st.l,st.b,0,st.D,fs].join(' ')+' := by',
        '  have heq : ('+list(st.xs)+' : List ℕ).toFinset = ('+fs+' : Finset ℕ) := by decide',
        '  rw [← heq]','  exact derive_of_valid (by decide) (by decide) v'+i,'');
    }
    lines.push('end MathFleet.W114.ZeroThree.Branch61','');
    return lines.join('\n');
  }
  return {proofs:proofs.map(p=>[p.size,p.refs.length]),roots:outRoots,src:render(proofs.length,outRoots),sample:render(1,[0])};
}

if (require.main === module) {
  const fs=require("node:fs");
  const path=require("node:path");
  const input=fs.readFileSync(path.join(__dirname,"branch61-certificate.jsonl"),"utf8");
  const root={l:45,b:61,c:2,D:"33554432",xs:[13,19,43,61]};
  const {dict,roots}=decode(input,root);
  const output=emitZeroChunks(dict,roots);
  process.stdout.write(output.src);
}

module.exports = {decode, key, sorted, orderedChildren, comp};
