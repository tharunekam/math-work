import {readFileSync} from "node:fs";
import {polygonRelations} from "./polygon_field_relations.mjs";

function verifySerializedWitnesses(strata, fields) {
  const stats={cases:0,sectors_compared:0,zero_identities:0,pure_cases:0,failed:[],max_weight:0};
  for(const packet of strata) {
    const [n,m]=packet.orders, phase=packet.phase, N=2*n;
    const F=fields.find(f=>f.n===n);
    if(!F || F.N!==N || packet.p!==F.p || packet.w!==F.w)throw Error("field metadata");
    const p=F.p, root=F.w, rel=F.relation.map(BigInt), powers=[1];
    for(let k=1;k<=N;k++)powers.push(powers[k-1]*root%p);
    if(powers[N]!==1||powers.slice(1,N).includes(1))throw Error("residue order");
    function trim(v) {while(v.length&&v.at(-1)===0n)v.pop();return v;}
    function add(a,b,sign) {
      return trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]??0n)+sign*(b[i]??0n)));
    }
    function mul(a,b) {
      if(!a.length||!b.length)return [];
      const c=Array(a.length+b.length-1).fill(0n);
      a.forEach((x,i)=>{if(x!==0n)b.forEach((y,j)=>{if(y!==0n)c[i+j]+=x*y;});});
      return trim(c);
    }
    const mod = a=>(a%p+p)%p;
    function scalar(residue, producer) {
      let dense=null;
      return {r:mod(residue),coeff(){return dense??(dense=producer());}};
    }
    const sum=(a,b)=>scalar(a.r+b.r,()=>add(a.coeff(),b.coeff(),1n));
    const sub=(a,b)=>scalar(a.r-b.r,()=>add(a.coeff(),b.coeff(),-1n));
    const times=(a,b)=>scalar(a.r*b.r,()=>mul(a.coeff(),b.coeff()));
    const lit=a=>scalar(a,()=>a?[BigInt(a)]:[]);
    const power=k=>scalar(powers[k],()=>[...Array(k).fill(0n),1n]);
    const cos=e=>sum(power(e),power(N-e));
    const chord=e=>sub(lit(2),cos(e));
    function checksZero(a) {
      if(a.r!==0)return false;
      const v=a.coeff().slice();
      while(v.length>=rel.length) {
        const t=v.at(-1),d=v.length-rel.length;
        rel.forEach((x,i)=>{v[d+i]-=t*x;});
        trim(v);
      }
      if(v.length)return false;
      stats.zero_identities++;
      return true;
    }
    const sectors=fixed=>{
      const other=fixed===n?m:n, rows=[];
      for(let k=1;2*k<=fixed;k++)rows.push([lit(0),lit(0),chord(2*k*(n/fixed)),2*k===fixed?fixed/2:fixed]);
      for(let k=1;2*k<=other;k++)rows.push([chord(2*k*(n/other)),lit(0),lit(0),2*k===other?other/2:other]);
      for(let j=0;j<Math.floor((n+2-phase)/2);j++){
        const e=2*j+phase;
        rows.push([lit(1),sub(lit(0),cos(e)),lit(1),e===0||e===n?m:2*m]);
      }
      return rows;
    };
    const expected=[];
    for(const fixed of (n===m?[n]:[n,m]))
      for(let i=0;i<Math.floor(fixed/2);i++)
        for(let j=0;j<Math.floor((n+2-phase)/2);j++)expected.push([fixed,i,j]);
    if(expected.length!==packet.witnesses.length)throw Error("missing first collision");
    for(let index=0;index<expected.length;index++){
      const [fixed,i,j,first,second]=packet.witnesses[index];
      if(expected[index].join()!==[fixed,i,j].join())throw Error("incomplete first collisions");
      const rows=sectors(fixed);
      if(first>=rows.length||second>=rows.length)throw Error("missing row");
      const c=cos(2*j+phase),h=sub(lit(1),chord(2*(i+1)*(n/fixed)));
      const forms=rows.map(([q,b,k,weight])=>[sum(times(q,c),b),sub(k,times(q,h)),weight]);
      const start=stats.zero_identities;
      const pure=packet.pure_residue_cases.includes(index);
      function excludes(a,b) {
        stats.sectors_compared++;
        const d=sub(b[1],a[1]),v=sub(a[0],b[0]);
        if(mod(d.r*d.r-c.r*d.r*v.r+h.r*v.r*v.r)!==0)return true;
        return !pure && v.r!==0&&(checksZero(d)||checksZero(sub(d,v))||checksZero(sum(d,v)));
      }
      if(!excludes(forms[first],forms[second]))stats.failed.push([n,m,phase,index,'same']);
      for(const id of [first,second]){
        const total=forms.reduce((v,t)=>v+(excludes(forms[id],t)?0:t[2]),0);
        if(total>n+m)stats.failed.push([n,m,phase,index,id,total]);
        stats.max_weight=Math.max(stats.max_weight,total);
      }
      if(pure){if(stats.zero_identities!==start)throw Error("unexpected quotient use");stats.pure_cases++;}
      stats.cases++;
    }
  }
  return stats;
}

const path=new URL("../certificates/polygon/small-ring-witnesses.json",import.meta.url);
const table=JSON.parse(readFileSync(path,"utf8"));
const result=verifySerializedWitnesses(table.strata,polygonRelations());
console.log(JSON.stringify(result,null,2));
if(result.cases!==3194 || result.pure_cases!==2990 || result.failed.length) process.exitCode=1;
