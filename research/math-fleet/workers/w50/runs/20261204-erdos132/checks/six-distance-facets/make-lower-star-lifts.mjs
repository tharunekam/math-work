// Produce exact orbit injections for every hereditary four- and five-pin star.
// node make-lower-star-lifts.mjs seven-anchor-word-banks.json four-hue-seven.gram anchored-five-hue.gram output
import assert from "node:assert/strict";
import {readFileSync,writeFileSync,mkdirSync} from "node:fs";
import {join} from "node:path";
const bank=JSON.parse(readFileSync(process.argv[2],"utf8"));
const gram=p=>readFileSync(p,"utf8").split(/\r?\n/).filter(x=>x&&!x.startsWith("#")).map(s=>s.split(":")[0]);
const lower=gram(process.argv[3]),upper=gram(process.argv[4]),dest=process.argv[5];
const list=n=>Array.from({length:n},(_,i)=>i);
function edge(n,i,j){if(i>j)[i,j]=[j,i];return i*(2*n-1-i)/2+j-i-1;}
function plan(n,q){let a=[];for(let i=0;i<q.length;i++)for(let j=i+1;j<q.length;j++)a.push(edge(n,q[i],q[j]));return a;}
function permutations(xs){return !xs.length?[[]]:xs.flatMap((x,i)=>permutations(xs.filter((_,j)=>i!==j)).map(p=>[x,...p]));}
const order=Array.from({length:7},(_,n)=>permutations(list(n)).map(q=>[q,plan(n,q)]));
function normalized(w,ix,k){
  let m=[-1,-1,-1,-1,-1],h=0,c=0;for(const i of ix){let v=+w[i];if(m[v]<0)m[v]=c++;h=k*h+m[v];}return h;
}
function raw(h,n,k){let a=Array(n);for(let j=n-1;j>=0;j--){a[j]=h%k;h=Math.floor(h/k);}return a;}
function roots(k){
  let orders=order[4],seen=new Set(),out=[];
  for(let z=0;z<k**6;z++){let w=raw(z,6,k),h=normalized(w,orders[0][1],k);if(h===0||seen.has(h))continue;
    let lo=Infinity;for(const [,p] of orders){const value=normalized(w,p,k);seen.add(value);lo=Math.min(lo,value);}out.push(raw(lo,6,k).join(""));}
  return out;
}
function grow(w,n,k,s){
  let a=[],pos=0;for(let i=0;i<n;i++){for(let j=i+1;j<n;j++)a.push(+w[pos++]);a.push(s%k);s=Math.floor(s/k);}return a;
}
function project(s,i,k){const b=k**i;return s%b+b*Math.floor(s/(k*b));}
function pack(xs){return xs.reduceRight((a,x)=>16*a+x,0).toString(36);}
function maps(inner,n,perm,outer){
  const inverse=Array(n),palette=Array(1+Math.max(...[...inner].map(Number))).fill(-1);
  perm.forEach((j,i)=>inverse[j]=i);let at=0;
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){const a=+inner[at++],b=outer[edge(n,inverse[i],inverse[j])];
    assert(palette[a]<0||palette[a]===b);palette[a]=b;}
  assert(palette.every(c=>c>=0)&&new Set(palette).size===palette.length);return [pack(inverse),pack(palette)];
}
function stage(n,k,previous,allowed,impossible){
  let existing=new Set(),needed=new Set(),roots=[];
  for(const w of previous)for(const [,plan] of order[n])existing.add(normalized(w,plan,k));
  for(const [index,base] of previous.entries()){
    const masks=list(n).map(d=>{
      const seq=plan(n,list(n).filter(j=>j!==d)).map(e=>+base[e]);
      let m=0n;for(let s=0;s<k**(n-1);s++){
        if(existing.has(normalized(grow(seq,n-1,k,s),order[n][0][1],k)))m|=1n<<BigInt(s);
      }return m;
    });
    const stars=[];for(let s=0;s<k**n;s++)if(masks.every((m,i)=>((m>>BigInt(project(s,i,k)))&1n)!==0n)){
      const code=normalized(grow(base,n,k,s),order[n+1][0][1],k);needed.add(code);stars.push(s);}
    roots.push({base,index,masks:masks.map(m=>m.toString(16)),stars});
  }
  const models=allowed.concat(impossible);
  const match=new Map();for(const [x,w] of models.entries())for(const [v,e] of order[n+1]){
    const h=normalized(w,e,k);if(needed.has(h)&&!match.has(h))match.set(h,[x,v]);
  }
  assert.equal(needed.size,match.size);
  const histogram=Array(models.length).fill(0), lines=[];
  for(const r of roots){for(const s of r.stars){
    const w=grow(r.base,n,k,s),h=normalized(w,order[n+1][0][1],k),[idx,p]=match.get(h);
    const [sites,colors]=maps(models[idx],n+1,p,w);histogram[idx]++;
    lines.push([r.index,s,idx,sites,colors].join(" "));
  }delete r.stars;}
  assert(histogram.every(h=>h>0));
  const meta={old_order:n,palette:k,positive_targets:allowed.length,negative_targets:impossible.length,targets:models,roots,histogram};
  const summary={old_order:n,palette:k,roots:roots.length,stars:roots.length*k**n,hereditary:lines.length,
    positive_lifts:histogram.slice(0,allowed.length).reduce((a,b)=>a+b,0),negative_lifts:histogram.slice(allowed.length).reduce((a,b)=>a+b,0),
    positive_targets:allowed.length,negative_targets:impossible.length};
  if(dest){mkdirSync(dest,{recursive:true});
    writeFileSync(join(dest,"stage-"+n+"-"+k+".json"),JSON.stringify(meta)+"\n");
    writeFileSync(join(dest,"stage-"+n+"-"+k+".lifts"),lines.join("\n")+"\n");}
  return summary;
}
const five4=bank.five.filter(w=>Math.max(...[...w].map(Number))<4),six4=bank.six;
const low5=lower.filter(w=>w.length===10),low6=lower.filter(w=>w.length===15),up5=upper.filter(w=>w.length===10);
const summaries=[stage(4,4,roots(4),five4,low5),stage(4,5,roots(5),bank.five,low5.concat(up5)),stage(5,4,five4,six4,low6)];
assert.deepEqual(summaries.map(z=>z.hereditary),[5349,14341,34475]);
console.log(JSON.stringify(summaries,null,2));
