// Exact lookahead on the original 278-cell geometric clauses, with unrestricted opposite parity.
"use strict";
const fs = require("node:fs");
function test(xs,side,limit=xs.length,passes=200){const n=278,cls=[];for(let d=1;2*d<n;d++)for(let a=0;a+2*d<n;a++)cls.push([-(a+1),-(a+d+1),-(a+2*d+1)]);for(let d=1;16*d<n;d++)for(let a=0;a+16*d<n;a++)cls.push(Array.from({length:17},(_,j)=>1+a+j*d));const index=x=>2*Math.abs(x)+(x<0?1:0), w=Array.from({length:2*n+4},()=>[]),a=new Int8Array(n+1),w1=new Int8Array(cls.length),w2=new Int8Array(cls.length);w2.fill(1);for(let c=0;c<cls.length;c++){w[index(cls[c][0])].push(c);w[index(cls[c][1])].push(c)}
let write=0,read=0;const queue=new Int16Array(n+2);
function put(lit){const v=a[Math.abs(lit)]*Math.sign(lit);if(v<0)return false;if(!v){queue[write++]=lit;a[Math.abs(lit)]=Math.sign(lit)}return true}
function rollback(i){while(write>i)a[Math.abs(queue[--write])]=0;read=Math.min(i,read)}
function prop(){while(read<write){const lit=-queue[read++],ws=w[index(lit)];for(let j=0;j<ws.length;){const c=ws[j],row=cls[c],first=row[w1[c]]===lit,oi=first?w2[c]:w1[c],other=row[oi],ov=a[Math.abs(other)]*Math.sign(other);if(ov===1){j++;continue}let k=-1;for(let h=0;h<row.length;h++){const z=row[h];if(h!==oi&&z!==lit&&a[Math.abs(z)]*Math.sign(z)>=0){k=h;break}}if(k>=0){if(first)w1[c]=k;else w2[c]=k;w[index(row[k])].push(c);ws[j]=ws.at(-1);ws.pop();continue}j++;if(ov<0)return c+1;put(other)}}return 0}
const output=[];let count=0,nodes=0,depth=0,probes=0;
function search(decisions,board,tree){
   if(++nodes>100000000)throw Error("nodes");
   depth=Math.max(depth,decisions);
   let best=0,bs=-1;
   for(let x=2-side;x<=n;x+=2){if(a[x])continue;let pos=0,neg=0,forced=0;
      for(const l of [x,-x]){const t=write;put(l);probes++;const z=prop();const moved=write-t;rollback(t);
        if(z){tree.units.push(-l);put(-l);if(prop()){tree.closed=true;return true}forced=1;break}
        if(l>0)pos=moved;else neg=moved}
      if(forced)continue;
      const score=pos*neg+0.1*(pos+neg);
      if(score>bs){bs=score;best=x}
   }
   while(best&&a[best]){best=0;for(let x=2-side;x<=n;x+=2)if(!a[x]){best=x;break}}
   if(!best){for(let x=2-side;x<=n;x+=2)if(!a[x]){best=x;break}}
   if(!best)return false;
   tree.split=best;tree.arms=[];
   for(const l of [best,-best]){const t=write;put(l);const child={units:[]};tree.arms.push(child);const c=prop();if(c)child.closed=true;else if(!search(decisions+1,board,child))return false;rollback(t)}
   return true
}
for(let i=0;i<limit;i++){rollback(0);let red=new Set(xs[i]);for(let j=0;j<139;j++)put((red.has(j)?1:-1)*(2*j+side+1));const t={units:[]},ni=nodes,pi=probes;let ok=true;const c=prop();if(c)t.closed=true;else ok=search(0,i,t);if(ok)count++;output.push({ok,nodes:nodes-ni,probes:probes-pi,tree:t})}
return {count,nodes,depth,probes,output}
}
function generate(points,tree,name,emitSource=true){
 const rows=[],occ=Array.from({length:556},()=>[]);
 for(let d=1;2*d<278;d++)for(let a=0;a+2*d<278;a++)rows.push([-(a+1),-(a+d+1),-(a+2*d+1)]);
 for(let d=1;16*d<278;d++)for(let a=0;a+16*d<278;a++)rows.push(Array.from({length:17},(_,j)=>a+j*d+1));
 function ix(l){return 2*(Math.abs(l)-1)+(l<0?1:0)}
 rows.forEach((r,i)=>r.forEach(l=>occ[ix(l)].push(i)));
 const nodes=[],scopes=[[]],M=new Set(points);
 function newScope(){scopes.push([]);return scopes.length-1}
 function add(sc,item){const i=nodes.length;item.sc=sc;scopes[sc].push(i);nodes.push(item);return i}
 function fresh(){return {val:new Int32Array(279).fill(-1),pending:[],at:0}}
 function clone(s){return {val:s.val.slice(),pending:[],at:0}}
 function set(s,l,node){const i=Math.abs(l);if(s.val[i]!==-1)throw Error('repeat');s.val[i]=node;s.pending.push(l)}
 const base=fresh();for(let k=0;k<139;k++){const l=(2*k+1)*(M.has(k)?1:-1);set(base,l,add(0,{kind:'pin',l,k}))}
 function prop(s,sc){while(s.at<s.pending.length){const f=s.pending[s.at++];for(const rid of occ[ix(-f)]){const r=rows[rid];let open=0,unit=0,ok=false;
    for(const z of r){const nd=s.val[Math.abs(z)];if(nd<0){open++;unit=z;if(open>1)break}else if(nodes[nd].l===z){ok=true;break}}
    if(ok||open>1)continue;const ds=r.map(z=>s.val[Math.abs(z)]);
    if(!open)return add(sc,{kind:'conflict',r:rid,ds});
    set(s,unit,add(sc,{kind:'row',r:rid,ds,l:unit}));
 }}return -1}
 function work(s,tree,sc){let end=prop(s,sc);if(end>=0)return end;
   for(const l of tree.units){let known=s.val[Math.abs(l)];if(known>=0){if(nodes[known].l!==l)throw Error('unit disagrees');continue}
    const temp=clone(s),ss=newScope(),assume=add(ss,{kind:'assume',l:-l});set(temp,-l,assume);const bad=prop(temp,ss);if(bad<0)throw Error('failed literal has no contradiction');
    set(s,l,add(sc,{kind:'failed',l,ss,bad,assume}));end=prop(s,sc);if(end>=0)return end;
   }
   if(!tree.split)throw Error('nonterminal contradiction did not replay');
   const x=tree.split,i=s.val[x];if(i>=0)return work(s,tree.arms[nodes[i].l===x?0:1],sc);
   let arms=[];for(const l of [x,-x]){const temp=clone(s),ss=newScope(),assume=add(ss,{kind:'assume',l});set(temp,l,assume);arms.push({ss,assume,bad:work(temp,tree.arms[arms.length],ss)})}
   return add(sc,{kind:'fork',x,arms});
 }
 const root=work(base,tree,0),used=new Set();
 function mark(i){if(i===-1||used.has(i))return;used.add(i);const o=nodes[i];if(o.ds)o.ds.forEach(mark);if(o.kind==='failed')mark(o.bad);if(o.kind==='fork')o.arms.forEach(a=>mark(a.bad))}
 mark(root);
 const count={};for(const i of used){const k=nodes[i].kind;count[k]=(count[k]||0)+1}
 if(emitSource==="tree"){
  const colors=[],leafSet=new Map();let splits=0;
  function leaf(idx){let id=leafSet.get(idx);if(id!==undefined)return id;id=colors.length;leafSet.set(idx,id);
    const r=rows[idx],a=Math.abs(r[0])-1,d=Math.abs(r[1])-1-a;colors.push({red:r[0]<0,a,d});return id}
  function fork(x,f,t){const i=colors.length;colors.push({x,f,t});splits++;return i}
  function visit(sc){let rest=-1;for(let j=scopes[sc].length-1;j>=0;j--){const i=scopes[sc][j];if(!used.has(i))continue;const n=nodes[i];
    if(n.kind==='conflict')rest=leaf(n.r);
    else if(n.kind==='fork')rest=fork(n.x-1,visit(n.arms[1].ss),visit(n.arms[0].ss));
    else if(n.kind==='row'||n.kind==='failed'){if(rest<0)throw Error("disconnected proof");const no=n.kind==='row'?leaf(n.r):visit(n.ss);
      rest=n.l>0?fork(n.l-1,no,rest):fork(-n.l-1,rest,no)}
  }if(rest<0)throw Error("no terminal contradiction");return rest}
  const root=visit(0);return {data:colors,root,splits,count};
 }
 if(!emitSource)return count;
 function exp(o,hole='opposite'){const r=rows[o.r],a=Math.abs(r[0])-1,d=Math.abs(r[1])-a-1;const proofs=o.ds.map(i=>i<0?hole:'v'+i);
 return (r[0]<0?'m.free ':'no_blue f m ')+a+' '+d+' (by decide) (by decide) '+proofs.join(' ')}
 function lines(sc,indent,end){let out='';const pad=' '.repeat(indent);for(const i of scopes[sc]){if(!used.has(i))continue;let o=nodes[i],val=o.l>0?'true':'false',target='f '+(Math.abs(o.l)-1)+'='+val;const force=o.l>0?'forceTrue':'forceFalse';
 if(o.kind==='assume')continue;
 if(o.kind==='pin')out+=pad+'have v'+i+' : '+target+' := fixed '+o.k+' (by decide)\n';
 if(o.kind==='row')out+=pad+'have v'+i+' : '+target+' := '+force+' _ (fun opposite => '+exp(o)+')\n';
 if(o.kind==='failed'){out+=pad+'have v'+i+' : '+target+' := by\n'+pad+'  apply '+force+'\n'+pad+'  intro v'+o.assume+'\n'+lines(o.ss,indent+2,o.bad)}
 if(o.kind==='conflict')out+=pad+(i===end?'exact ':'have v'+i+' : False := ')+exp(o)+'\n';
 if(o.kind==='fork'){out+=pad+(i===end?'':'have v'+i+' : False := by\n'+pad+'  ')+'cases eqn : f '+(o.x-1)+' with\n';for(const [v,b] of [[false,o.arms[1]],[true,o.arms[0]]]){out+=pad+'| '+String(v)+' =>\n'+pad+'  have v'+b.assume+' := eqn\n'+lines(b.ss,indent+2,b.bad)}}
 }return out}
 const src='import Embed12Rules\n\nnamespace Green17Embed12\n\nset_option maxRecDepth 4000\nset_option maxHeartbeats 2000000\n\ndef points'+name+' : List Nat := ['+points.join(',')+']\n\ntheorem exclude'+name+' (f : Nat → Bool) (m : Coloring f) (fixed : Pinned f points'+name+') : False := by\n'+lines(0,2,root)+'\ntheorem both'+name+' (f : Nat → Bool) (m : Coloring f) :\n    (¬Pinned f points'+name+') ∧ (¬∀ i : Nat, i<139 → f (2*i+1)=decide (138-i∈points'+name+')) :=\n  both points'+name+' exclude'+name+' f m\n\n#print axioms exclude'+name+'\n#print axioms both'+name+'\nend Green17Embed12\n';
 return {src,count}
}
const [casepath,indexText,out]=process.argv.slice(2);
const rec=JSON.parse(fs.readFileSync(casepath,'utf8')).find(r=>r.i===Number(indexText));
if(!rec||!rec.ok)throw Error("missing positive native case");
const index=Number(indexText),proof=generate(rec.pattern,rec.tree,"N"+index,"tree");
function expr(id){const o=proof.data[id];if("red" in o)return "("+(o.red?"Tree.red":"Tree.blue")+" "+o.a+" "+o.d+")";return "(Tree.split "+o.x+" "+expr(o.f)+" "+expr(o.t)+")"}
const c="import Embed12Tree\n\nnamespace Green17Embed12.TreeCertificate\n\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\ndef p"+index+" : List Nat := ["+rec.pattern.join(",")+"]\n\ndef t"+index+" : Tree :=\n  "+expr(proof.root)+"\n\ntheorem k"+index+" : check (initial p"+index+" 139) t"+index+"=true := by decide +kernel\n\ntheorem absent"+index+" (f : Nat → Bool) (m : Coloring f) :\n    (¬Pinned f p"+index+") ∧ (¬∀ i : Nat, i<139 → f (2*i+1)=decide (138-i∈p"+index+")) :=\n  both p"+index+" (exclude p"+index+" t"+index+" k"+index+") f m\n\n#print axioms absent"+index+"\nend Green17Embed12.TreeCertificate\n";
fs.writeFileSync(out,c);console.log(JSON.stringify({index,nodes:proof.splits,bytes:Buffer.byteLength(c)}));
