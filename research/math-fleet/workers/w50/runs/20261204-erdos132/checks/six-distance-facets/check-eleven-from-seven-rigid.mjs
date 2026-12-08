// Usage: node check-eleven-from-seven-rigid.mjs applet_data.json
// Source data: alonamit1729/affinemess-applets tools/fixed-distances/data/applet_data.json.
// Each coordinate is parsed from exact, and every published edge-class equivalence is checked.
// Field elements are integer vectors in the real cyclotomic power basis, with a positive denominator.
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import assert from "node:assert/strict";
function cyclotomicField(m) {
  const polynomials={4:[0,1],8:[-2,0,1],12:[-3,0,1],20:[5,0,-5,0,1],
    28:[-7,0,14,0,-7,0,1],36:[-3,0,9,0,-6,0,1]};
  const mod=polynomials[m].map(BigInt),deg=mod.length-1;
  const abs=a=>a<0n?-a:a;
  function gcd(a,b){a=abs(a);b=abs(b);while(b!==0n)[a,b]=[b,a%b];return a;}
  function elem(p,d=1n){
    p=p.slice();while(p.length<deg)p.push(0n);
    for(let i=p.length-1;i>=deg;i--){const t=p[i];if(t)for(let j=0;j<deg;j++)p[i-deg+j]-=t*mod[j];}
    p.length=deg;let g=abs(d);for(const a of p)if(g!==1n)g=gcd(g,a);
    if(d<0n)g=-g;
    if(!g)throw Error("zero denominator");
    if(g!==1n){p=p.map(a=>a/g);d/=g;}return {p,d,key:d+":"+p.join(",")};
  }
  const ints=new Map();
  function integer(i){i=BigInt(i);if(!ints.has(i))ints.set(i,elem([i]));return ints.get(i);}
  const zero=integer(0),one=integer(1);
  function add(a,b){if(a===zero)return b;if(b===zero)return a;return elem(a.p.map((v,i)=>v*b.d+b.p[i]*a.d),a.d*b.d);}
  function sub(a,b){if(a.key===b.key)return zero;return elem(a.p.map((v,i)=>v*b.d-b.p[i]*a.d),a.d*b.d);}
  function mul(a,b){const p=Array(2*deg-1).fill(0n);for(let i=0;i<deg;i++)if(a.p[i])for(let j=0;j<deg;j++)if(b.p[j])p[i+j]+=a.p[i]*b.p[j];return elem(p,a.d*b.d);}
  function scalar(a,num,den=1){return elem(a.p.map(v=>v*BigInt(num)),a.d*BigInt(den));}
  const inverses=new Map();
  function inverse(x){
    if(inverses.has(x.key))return inverses.get(x.key);
    if(x.key===zero.key)throw Error("dividing by zero");
    let cols=Array.from({length:deg},(_,j)=>mul(x,elem(Array(j).fill(0n).concat(1n))));
    let a=Array.from({length:deg},(_,i)=>[...cols.map(c=>c.p[i]*(x.d/c.d)),i===0?x.d:0n]);
    for(let i=0;i<deg;i++){
      let p=i;while(p<deg&&!a[p][i])p++;if(p===deg)throw Error("singular cyclotomic element");
      [a[i],a[p]]=[a[p],a[i]];
      for(let j=0;j<deg;j++)if(j!==i&&a[j][i]){
        let u=a[i][i],v=a[j][i],g=gcd(u,v);u/=g;v/=g;
        a[j]=a[j].map((c,k)=>u*c-v*a[i][k]);let h=a[j].reduce(gcd,0n);if(h>1n)a[j]=a[j].map(c=>c/h);
      }
    }
    let den=a.reduce((d,row,i)=>d*abs(row[i])/gcd(d,row[i]),1n);
    let out=elem(a.map((r,i)=>r[deg]*(den/r[i])),den);
    if(mul(x,out).key!==one.key)throw Error("inverse failed");
    inverses.set(x.key,out);return out;
  }
  const theta=elem([0n,1n]),T=[integer(2),theta];
  for(let i=2;i<=m;i++)T.push(sub(mul(theta,T[i-1]),T[i-2]));
  if(T[m].key!==integer(2).key)throw Error("cyclotomic trace mismatch");
  const cos=j=>scalar(T[(j%m+m)%m],1,2);
  function radical(k){if(k===2&&m%8===0)return T[m/8];if(k===3&&m%12===0)return T[m/12];
    if(k===5&&m%5===0)return add(one,scalar(T[m/5],2));throw Error("missing square root "+k);}
  function parse(s) {
    s=s.replaceAll("−","-").replaceAll("·","*");
    let vals=[],pos=0;function save(v){const id=vals.push(v)-1;return "@"+id+"#";}
    s=s.replace(/(cos|sin)\((\d*)π(?:\*(\d+))?\/(\d+)\)/g,(_,f,a,b,c)=>{
      const j=m*Number(a||1)*Number(b||1)/(2*Number(c));if(!Number.isInteger(j))throw Error("unavailable angle in "+s);
      return save(cos(f==="cos"?j:m/4-j));
    }).replace(/√(\d+)/g,(_,n)=>save(radical(Number(n))));
    function atom(){const t=s[pos];if(t==="-"){pos++;return scalar(atom(),-1);}
      if(t==="+"){pos++;return atom();}
      if(t==="("){pos++;let x=expr();if(s[pos++]!==")")throw Error("missing close");return x;}
      let r;if(t==="@"){r=/^@(\d+)#/.exec(s.slice(pos));pos+=r[0].length;return vals[Number(r[1])];}
      r=/^\d+/.exec(s.slice(pos));if(!r)throw Error("unrecognized coordinate "+s.slice(pos));pos+=r[0].length;return integer(r[0]);
    }
    function term(){let x=atom();while(pos<s.length&&s[pos]!==")"&&s[pos]!=="+"&&s[pos]!=="-"){
      const c=s[pos];if(c==="*"||c==="/")pos++;let y=atom();x=mul(x,c==="/"?inverse(y):y);}
      return x;}
    function expr(){let x=term();while(pos<s.length&&(s[pos]==="+"||s[pos]==="-")){const c=s[pos++],y=term();x=c==="+"?add(x,y):sub(x,y);}return x;}
    let out=expr();if(pos!==s.length)throw Error("leftover coordinate "+s);return out;
  }
  return {zero,one,integer,add,sub,mul,scalar,inverse,parse,radical};
}
function testAnchor(model,hexagon=false) {
  const symbols=model.exact.flat().join(" ");
  const m=symbols.includes("/9)")?36:symbols.includes("/7)")?28:symbols.includes("/5)")?20:
    symbols.includes("√3")?12:symbols.includes("√2")?8:4;
  const F=cyclotomicField(m),{add,sub,mul,scalar,inverse,zero}=F;
  const point=(x,y)=>({x,y,key:x.key+";"+y.key}),v=model.exact.map(([x,y])=>point(F.parse(x),F.parse(y)));
  const minus=(p,q)=>point(sub(p.x,q.x),sub(p.y,q.y));const sq=p=>add(mul(p.x,p.x),mul(p.y,p.y));
  const norm=v.map(sq),dist=(a,b)=>sq(minus(a,b));
  const P=new Map(),freq=new Map(),hues=new Map();let idx=0;
  for(let i=0;i<7;i++)for(let j=i+1;j<7;j++){const t=dist(v[i],v[j]),c=model.cls[idx++];
    if(hues.has(c)&&hues.get(c)!==t.key)throw Error("source distance mismatch");
    hues.set(c,t.key);P.set(t.key,t);freq.set(t.key,1+(freq.get(t.key)||0));}
  if(P.size!==model.d||hues.size!==P.size||v.some((p,i)=>v.slice(0,i).some(q=>p.key===q.key)))throw Error("bad anchor");
  const palette=[...P.values()],old=new Set(v.map(p=>p.key)),candidates=new Map(),tested=new Set();
  function consider(p){
    if(old.has(p.key)||tested.has(p.key))return;tested.add(p.key);
    const counts=new Map(freq),incoming=[];
    for(const a of v){const t=dist(a,p).key;incoming.push(t);const ct=1+(counts.get(t)||0);counts.set(t,ct);
      if(ct>13||counts.size>5)return;}
    candidates.set(p.key,{p,incoming});
  }
  function equation(i,j){const diff=minus(v[j],v[i]);return {x:scalar(diff.x,2),y:scalar(diff.y,2),base:sub(norm[j],norm[i])};}
  function solver(a,b){const det=sub(mul(a.x,b.y),mul(a.y,b.x));if(det.key===zero.key)return null;
    const iv=inverse(det),x1=mul(iv,b.y),x2=scalar(mul(iv,a.y),-1),y1=scalar(mul(iv,b.x),-1),y2=mul(iv,a.x);
    return (rhs1,rhs2)=>point(add(mul(x1,rhs1),mul(x2,rhs2)),add(mul(y1,rhs1),mul(y2,rhs2)));
  }
  const maxCollinear=[];
  for(let i=0;i<7;i++)for(let j=i+1;j<7;j++){
    const a=equation(i,j);let line=2;for(let k=0;k<7;k++)if(k!==i&&k!==j&&!solver(a,equation(i,k)))line++;
    maxCollinear.push(line);
    for(let k=j+1;k<7;k++){
      const b=equation(i,k),solve=solver(a,b);
      if(solve){consider(solve(a.base,b.base));
        for(const r of palette)for(const s of palette)for(const t of palette)
          consider(solve(add(a.base,sub(r,s)),add(b.base,sub(r,t))));
      }else if(hexagon){const remainder=[0,1,2,3,4,5,6].filter(z=>z!==i&&z!==j&&z!==k);
        for(let u=0;u<4;u++)for(let w=u+1;w<4;w++){
          const bis=equation(remainder[u],remainder[w]),cut=solver(a,bis);if(!cut)continue;
          for(const r of palette)for(const s of palette)consider(cut(add(a.base,sub(r,s)),bis.base));
        }
      }
    }
  }
  const maxLine=Math.max(...maxCollinear);
  if(maxLine>(hexagon?3:2*(model.d-3)+2))throw Error("too many collinear anchor sites");
  if(hexagon){const r3=F.radical(3);for(const p of v)if(p.key!==point(zero,zero).key){
    if(sq(p).key!==F.one.key)throw Error("hexagon frame");consider(point(scalar(mul(p.y,r3),-1),mul(p.x,r3)));
  }}
  const sites=[...candidates.values()],mutual=sites.map((a,i)=>sites.slice(0,i).map(b=>dist(a.p,b.p).key)),levels=[1,0,0,0,0],solutions=[];
  function search(chosen,start,counts){if(chosen.length===4){solutions.push(chosen.map(i=>sites[i].p.key));return;}
    for(let i=start;i<sites.length;i++){const next=new Map(counts);let valid=true;
      for(const t of [...sites[i].incoming,...chosen.map(j=>mutual[i][j])]){const cv=1+(next.get(t)||0);next.set(t,cv);
        if(next.size>5||cv>13){valid=false;break;}}
      if(valid){levels[chosen.length+1]++;search([...chosen,i],i+1,next);}
    }
  }
  search([],0,freq);return {field:m,model:model.label,old_hues:model.d,max_collinear:maxLine,tested:tested.size,levels,solutions};
}
const raw=readFileSync(process.argv[2]);
assert.equal(createHash("sha1").update("blob "+raw.length+"\0").update(raw).digest("hex"),"dc3e71e5fc21b7f642ce1b6d9db2b485ee0e78c5");
const {cats}=JSON.parse(raw);
const models=[...cats["7,3"].items,...cats["7,4"].items];
assert.deepEqual([cats["7,3"].items.length,cats["7,4"].items.length],[2,42]);
const results=models.map((model,i)=>testAnchor(model,i===1));
const all=results.reduce((a,r)=>a.map((v,i)=>v+r.levels[i]),[0,0,0,0,0]);
assert.deepEqual(all,[44,220,207,9,0]);
console.log(JSON.stringify({total_by_order_7_through_11:all,results},null,2));
