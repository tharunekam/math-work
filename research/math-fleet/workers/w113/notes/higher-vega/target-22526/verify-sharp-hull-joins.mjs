import fs from 'node:fs';
import path from 'node:path';
import {
  fileURLToPath
} from 'node:url';
const base = path.dirname(fileURLToPath(import.meta.url));
const sites = [1,2,3,4,5,6,7,8,9,10,12,14];
function adjacent(a,b) {
  if (a>b) return adjacent(b,a);
  if (a===b) return false;
  if (b<8) return [3,4,5].includes(b-a);
  if (a<8) return b<14 && (b-8)%3===Math.floor(a/3);
  if (b<14) return [1,5].includes(b-a);
  if (a<14) return (a-8)%2===b-14;
  return true;
}
const nb=sites.map(a=>sites.reduce((s,b,j)=>s+(adjacent(a,b)?1<<j:0),0));
const ind=Array.from({
  length:4096
},(_,m)=>m).filter(m=>nb.every((q,j)=>!(m>>j&1)||!(q&m)));
const profile=function(U){const N=nb.length,I=668,bit=(m,i)=>(m>>i)&1,indMax=ind.filter(m=>!ind.some(t=>m!==t&&(t&m)===m)),v=f=>Array.from({length:N},(_,j)=>f(j)),alpha=indMax.map(m=>v(i=>2-5*bit(m,i))),owner=indMax.filter(m=>m!==I).map(m=>v(i=>bit(I,i)-bit(m,i))),dec=[];for(let j=0;j<N;j++)if(!bit(I,j))dec.push(v(i=>(bit(U,j)?1:-1)*(10*bit(I,i)-3-5*bit(nb[j]&I,i))));const allowed=ind.filter(m=>(m&~U)===0),maximal=allowed.filter(m=>!allowed.some(t=>m!==t&&(m&t)===m));const fail=maximal.map(m=>v(i=>1-2*bit(I|m,i)));return {indMax,rows:[...alpha,...owner,...dec,...fail]};};
const intersectCone=function intersectCone(n,extra){
  const base=Array.from({
    length:n
  },(_,i)=>Array.from({
    length:n
  },(_,j)=>+(i===j))),rows=[...base],ones=(1n<<BigInt(n))-1n;
  let R=base.map((v,i)=>({
    v,active:ones^(1n<<BigInt(i))
  }));
  const pop=x=>{
    let c=0;
    while(x){
      x&=x-1n;
      c++;
    }
    return c;
  },gcd=(a,b)=>{
    a=Math.abs(a);
    b=Math.abs(b);
    while(b)[a,b]=[b,a%b];
    return a;
  },dot=(u,v)=>u.reduce((s,x,j)=>s+x*v[j],0),steps=[];
  for(const row of extra){
    const bit=1n<<BigInt(rows.length),pos=[],neg=[],zero=[];
    for(const e of R){
      const d=dot(row,e.v);
      if(!Number.isSafeInteger(d))throw Error('unsafe dot');
      if(d>0)pos.push([e,d]);
      else if(d<0)neg.push([e,d]);
      else zero.push({
        v:e.v,active:e.active|bit
      });
    }
    const next=zero.concat(pos.map(([e])=>e)),already=new Set(),adj=new Map();
    for(const [a,p]of pos)for(const[b,m]of neg){
      const shared=a.active&b.active;
      if(pop(shared)<n-2)continue;
      let yes=adj.get(shared);
      if(yes===undefined){
        let count=0;
        for(const e of R)if((e.active&shared)===shared&&++count>=3)break;
        yes=count===2;
        adj.set(shared,yes);
      }
      if(!yes)continue;
      let v=a.v.map((y,j)=>y*(-m)+b.v[j]*p);
      if(v.some(x=>!Number.isSafeInteger(x)))throw Error('unsafe ray');
      const g=v.reduce(gcd,0);
      v=v.map(z=>z/g);
      const key=v.join(',');
      if(!already.has(key)){
        already.add(key);
        next.push({
          v,active:shared|bit
        });
      }
    }R=next;
    steps.push([pos.length,neg.length,zero.length,R.length]);
    rows.push(row);
  }
  return{
    vertices:R.map(e=>e.v),steps,rows
  };
};
const trueMinima=function solve(v){
  const n=nb.length,lim=1<<n,full=lim-1,sub=new Int32Array(lim),E=new Float64Array(lim),G=new Float64Array(lim),s=v.reduce((a,b)=>a+b);
  for(let m=1;m<lim;m++){
    const b=m&-m,j=31-Math.clz32(b);
    sub[m]=sub[m^b]+v[j];
  }
  for(let m=1;m<lim;m++){
    const b=m&-m,j=31-Math.clz32(b),q=m^b;
    E[m]=E[q]+v[j]*sub[nb[j]&q];
    G[m]=G[q]+v[j]*sub[nb[j]];
  }
  let H=Infinity,cut=Infinity,hpair,bpair;
  for(let m=0;m<lim;m++){
    const r=s-2*sub[m];
    if(r<0)continue;
    for(let c=full^m;c;c^=c&-c){
      const bit=c&-c,j=31-Math.clz32(bit);
      if(r>2*v[j])continue;
      const ey=4*E[m]+2*r*sub[nb[j]&m],q=2*ey+4*E[full]-4*G[m]-2*r*sub[nb[j]];
      if(ey<H){
        H=ey;
        hpair=[m,j];
      }
      if(q<cut){
        cut=q;
        bpair=[m,j];
      }
    }
  }
  if(!Number.isSafeInteger(cut)||!Number.isSafeInteger(H))throw Error('unsafe integer');
  return {
    single:H,cut,den:4*s*s,hpair,bpair
  };
};
const decode=function decode(v,c){
  const n=v.length,p=c%(n+1),mask=Math.floor(c/(n+1)),S=v.reduce((s,x)=>s+x,0);
  if(!Number.isInteger(c)||c<0||mask>=1<<n||mask>>p&1)throw Error('endpoint code');
  const y=v.map((x,j)=>2*x*((mask>>j)&1));
  if(p<n)y[p]=S-y.reduce((s,x)=>s+x,0);
  if(y.some((x,k)=>!Number.isSafeInteger(x)||x<0||x>2*v[k])||y.reduce((s,x)=>s+x,0)!==S)throw Error('kernel half occupancy');
  return y;
};
const replayMixture=function exactMixture(W,terms,nb,decode){
  const S=W.map(v=>v.reduce((s,x)=>s+BigInt(x),0n)),n=W.length,d=terms.map(t=>BigInt(t.weight));
  if(d.some(x=>x<=0n)||d.length===0)throw Error('weight');
  const tot=d.reduce((p,x)=>p+x),self=[],mix=[];
  for(let i=0;i<n;i++)for(let j=0;j<=i;j++){
    let c=4n*S[i]*S[j]*tot;
    for(let t=0;t<terms.length;t++){
      let y=decode(W[i],terms[t].endpoint[i]),z=decode(W[j],terms[t].endpoint[j]);
      for(let x=0;x<nb.length;x++)for(let k=0;k<nb.length;k++)if(nb[x]>>k&1)c-=25n*d[t]*BigInt(y[x])*BigInt(z[k]);
    }
    if(c<0n)throw Error('mixture bound failed');
    (i===j?self:mix).push(c);
  }
  return {
    checks:self.length+mix.length,zero:self.concat(mix).filter(x=>x===0n).length
  };
};
function replay(p) {
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  if (p.mask!==22526||p.owner!==668||!eq(p.sites,sites)||![2,34].includes(p.flag)) throw Error('domain identity');
  const independent=intersectCone(sites.length,profile(p.flag).rows);
  if (!eq(independent.vertices,p.extremeRays)) throw Error('root generators');
  const W=p.extremeRays;
  const mins=W.map(trueMinima);
  const sharp=mins.flatMap((m,i)=>50*m.single===m.den?[i]:[]);
  if (!eq(sharp,p.sharp)||!mins.every((m,i)=>50*m.single<=m.den&&25*m.cut<=m.den&&(25*m.cut===m.den)===sharp.includes(i))) throw Error('vertex minimum');
  if (W.length!==p.policies.length) throw Error('join coverage');
  const C=sharp.map(i=>W[i]);
  let exactPairChecks=0,zeroControls=0,tables=0,mixed=0,largestLottery=0;
  for (const [i,entry] of p.policies.entries()) {
    const terms=entry.codes?[{
      weight:'1',endpoint:entry.codes
    }]:entry.terms;
    if (terms.length>1) mixed++;
    if (terms.some(t=>t.endpoint.length!==C.length+1)) throw Error('selector arity');
    const report=replayMixture([...C,W[i]],terms,nb,decode);
    exactPairChecks+=report.checks;
    zeroControls+=report.zero;
    tables+=terms.length;
    largestLottery=Math.max(largestLottery,terms.length);
  }
  return {
    flag:p.flag,physicalGenerators:W.length,sharp:sharp.length,joins:W.length,
    direct:W.length-mixed,lotteries:mixed,largestLottery,tables,exactPairChecks,zeroControls
  };
}
const rank=function(A){
  const gcd=(a,b)=>{
    if(a<0n)a=-a;
    if(b<0n)b=-b;
    while(b)[a,b]=[b,a%b];
    return a;
  },M=A.map(v=>v.map(BigInt));
  let h=0;
  for(let i=0;i<M[0].length&&h<M.length;i++){
    let k=h;
    while(k<M.length&&!M[k][i])k++;
    if(k===M.length)continue;
    [M[k],M[h]]=[M[h],M[k]];
    for(let j=h+1;j<M.length;j++){
      const a=M[h][i],b=M[j][i];
      if(!b)continue;
      let v=M[j].map((x,k)=>x*a-M[h][k]*b),d=v.reduce(gcd,0n);
      if(d>1n)v=v.map(x=>x/d);
      M[j]=v;
    }
    h++;
  }
  return h;
};
const completeJoins=function completeJoins(p,rank,nb,decode){
  let totals={
    flag:p.flag,hulls:0,fullDimensional:0,controls:0,sharpDimension:0,largest:0,sizes:[]
  };
  const C=p.sharp.map(i=>p.extremeRays[i]);
  totals.sharpDimension=rank(C)-1;
  const covered=new Set();
  for(const g of p.hullGroups){
    for(const extra of g.hulls){
      const W=C.concat(extra.map(([i])=>p.extremeRays[i])),Y=W.map((v,i)=>decode(v,i<C.length?g.anchor[i]:extra[i-C.length][1])),D=Y.map(y=>nb.map(m=>y.reduce((a,b,j)=>a+b*((m>>j)&1),0))),s=W.map(v=>v.reduce((a,b)=>a+b));
      for(const [i]of extra)covered.add(i);
      for(let i=0;i<W.length;i++)for(let j=0;j<=i;j++){
        const proj=Y[i].reduce((a,x,k)=>a+BigInt(x)*BigInt(D[j][k]),0n);
        if(25n*proj>4n*BigInt(s[i])*BigInt(s[j]))throw Error('whole hull quadratic control');
        totals.controls++;
      }
      const dim=rank(W)-1;
      totals.sizes.push([extra.length,dim]);
      if(dim===11)totals.fullDimensional++;
      totals.largest=Math.max(totals.largest,extra.length);
      totals.hulls++;
    }
  }
  if(!p.policies.every((q,i)=>!q.codes||covered.has(i)))throw Error('missing eligible ray');
  return totals;
};
const result=[2,34].map(flag=>(()=>{
  const p=JSON.parse(fs.readFileSync(path.join(base,'sharp-joins-'+flag+'.json'),'utf8'));
  return {
    single:replay(p),hulls:completeJoins(p,rank,nb,decode)
  };
})());
console.log(JSON.stringify(result,null,2));
