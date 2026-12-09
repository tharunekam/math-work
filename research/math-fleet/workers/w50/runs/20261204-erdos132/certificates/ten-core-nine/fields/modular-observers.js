'use strict';
function isPrime(n){for(let d=2;d*d<=n;d++)if(n%d===0)return false;return n>1;}
function modularField(p){
  const m=x=>{const r=x%p;return r<0?r+p:r;};
  const plus=(x,y)=>m(x+y),minus=(x,y)=>m(x-y),times=(x,y)=>m(x*y);
  function power(a,k){let b=1;for(;k;k=Math.floor(k/2),a=times(a,a))if(k%2)b=times(b,a);return b;}
  const inv=x=>{if(!x)throw Error('singular modular divisor');return power(x,p-2);};
  const div=(x,y)=>times(x,inv(y));
  const modulus=BigInt(p);
  const fraction=s=>{const [a,b='1']=String(s).split('/');return div(m(Number(BigInt(a)%modulus)),m(Number(BigInt(b)%modulus)));};
  function evalPoly(coeff,x){let y=0;for(let i=coeff.length-1;i>=0;i--)y=plus(times(x,y),coeff[i]);return y;}
  const sq=new Int32Array(p);sq.fill(-1);
  for(let a=0;a<=Math.floor(p/2);a++)sq[times(a,a)]=a;
  let nr=2;while(sq[nr]>=0)nr++;
  const pack=(a,b=0)=>m(a)+p*m(b);
  const add=(x,y)=>pack(x%p+y%p,Math.floor(x/p)+Math.floor(y/p));
  const sub=(x,y)=>pack(x%p-y%p,Math.floor(x/p)-Math.floor(y/p));
  const scale=(x,c)=>pack(times(x%p,c),times(Math.floor(x/p),c));
  function mul(x,y){
    const a=x%p,b=Math.floor(x/p),c=y%p,d=Math.floor(y/p);
    return pack(plus(times(a,c),times(nr,times(b,d))),plus(times(a,d),times(b,c)));
  }
  const sqrt=x=>sq[x]>=0?sq[x]:pack(0,sq[div(x,nr)]);
  return {p,plus,minus,times,div,inv,power,fraction,evalPoly,m,add,sub,scale,mul,sqrt,nr};
}
function chooseField(rec,minimum){
  for(let p=minimum;;p++){
    if(!isPrime(p))continue;
    const F=modularField(p);
    let coeff;
    try{coeff=rec.f.map(F.fraction);}catch{continue;}
    const d=coeff.slice(1).map((v,i)=>F.times(i+1,v));
    const parsed=rec.lengths.map(t=>t.map(F.fraction));
    for(let z=0;z<p;z++)if(!F.evalPoly(coeff,z)&&F.evalPoly(d,z)){
      const labels=parsed.map(a=>F.evalPoly(a,z));
      if(!labels.includes(0)&&new Set(labels).size===labels.length)return {F,z,labels};
    }
  }
}
function place(pattern,labels,F){
  const {plus,minus,times,div}=F, n=(1+Math.sqrt(1+8*pattern.length))/2;
  if(!Number.isInteger(n))throw Error('incorrect pair count');
  const D=Array.from({length:n},()=>Array(n).fill(0));let k=0;
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)D[i][j]=D[j][i]=labels[pattern[k++]];
  const G=D.map((row,i)=>row.map((d,j)=>div(minus(plus(D[0][i],D[0][j]),d),2)));
  for(let u=1;u<n;u++)for(let v=u+1;v<n;v++){
    const A=G[u][u],B=G[v][v],C=G[u][v],delta=minus(times(A,B),times(C,C));if(!delta)continue;
    const pins=G.map(row=>[div(minus(times(B,row[u]),times(C,row[v])),delta),div(minus(times(A,row[v]),times(C,row[u])),delta)]);
    const norm=q=>F.add(F.add(F.scale(F.mul(q[0],q[0]),A),F.scale(F.mul(q[1],q[1]),B)),F.scale(F.mul(q[0],q[1]),plus(C,C)));
    const dist=(x,y)=>norm([F.sub(x[0],y[0]),F.sub(x[1],y[1])]);
    for(let i=0;i<n;i++)for(let j=0;j<i;j++)if(dist(pins[i],pins[j])!==D[i][j])throw Error('bad Gram placement');
    return {pins,A,B,C,delta,dist,basis:[u,v]};
  }
  throw Error('degenerate template');
}
function candidates(pattern,rec,minPrime=100003,cap=9){
  const {F,z,labels}=chooseField(rec,minPrime), {plus,minus,times,div,add,sub,scale}=F;
  const {pins,A,B,C,delta,dist,basis}=place(pattern,labels,F);
  const forcedOld=pins.length-2*(cap-labels.length);
  if(forcedOld<2 && pins.length<=1+(cap-labels.length))throw Error('one old spoke may occur without any repeated spoke');
  const known=new Set(labels), buckets=new Map();
  const key=x=>x.join(',');
  function trial(x,gen){
    const k=key(x);
    if(!buckets.has(k)){
      const ds=pins.map(y=>dist(y,x));
      const fresh=[...new Set(ds.filter(d=>!known.has(d)))];
      buckets.set(k,{x,gen:[],fresh,eligible:fresh.length<=cap-known.size});
    }
    const b=buckets.get(k);if(b.eligible)b.gen.push(gen);
  }
  for(let i=0;i<pins.length;i++){
    const P=pins[i];
    for(let j=i+1;j<pins.length;j++){
      const Q=pins[j],u=minus(Q[0],P[0]),v=minus(Q[1],P[1]),S=dist(P,Q);
      if(!S)throw Error('vanishing base length');
      const a=plus(times(A,u),times(C,v)),b=plus(times(C,u),times(B,v)),den=F.inv(plus(S,S));
      for(let f=0;f<labels.length;f++)for(let g=0;g<labels.length;g++){
        const h=plus(minus(labels[f],labels[g]),S);
        const h2=div(minus(times(4,times(S,labels[f])),times(h,h)),delta),t=F.sqrt(h2);
        for(const sign of t?[1,-1]:[1]){
          const T=sign===1?t:sub(0,t);
          const x=[add(P[0],scale(sub(times(h,u),scale(T,b)),den)),add(P[1],scale(add(times(h,v),scale(T,a)),den))];
          if(dist(x,P)!==labels[f]||dist(x,Q)!==labels[g])throw Error('invalid circle');
          trial(x,{kind:'pair',i,j,f,g,root:T});
        }
      }
      if(forcedOld<=1){
        for(let k=0;k<pins.length;k++){
          const O=pins[k],proj=plus(times(minus(O[0],P[0]),a),times(minus(O[1],P[1]),b));
          const h=minus(S,plus(proj,proj));
          for(let f=0;f<labels.length;f++){
            const h2=div(minus(times(4,times(S,labels[f])),times(h,h)),delta),t=F.sqrt(h2);
            for(const sign of t?[1,-1]:[1]){
              const T=sign===1?t:sub(0,t);
              const x=[add(O[0],scale(sub(times(h,u),scale(T,b)),den)),add(O[1],scale(add(times(h,v),scale(T,a)),den))];
              if(dist(x,O)!==labels[f]||dist(x,P)!==dist(x,Q))throw Error('invalid circle and bisector');
              trial(x,{kind:'mixed',i,j,k,f,root:T});
            }
          }
        }
      }
      for(let k=j+1;k<pins.length;k++){
        const R=pins[k],u2=minus(R[0],P[0]),v2=minus(R[1],P[1]);
        const c=plus(times(A,u2),times(C,v2)),d=plus(times(C,u2),times(B,v2)),det=minus(times(a,d),times(b,c));
        if(!det)continue;
        const e=dist(P,R),d2=plus(det,det);
        const x=[plus(P[0],div(minus(times(S,d),times(e,b)),d2)),plus(P[1],div(minus(times(a,e),times(c,S)),d2))];
        if(dist(x,P)!==dist(x,Q)||dist(x,P)!==dist(x,R))throw Error('invalid circumcenter');
        trial(x,{kind:'center',i,j,k});
      }
    }
  }
  const freeAxes=[];
  if(forcedOld<1){
    const lines=[];
    for(let i=0;i<pins.length;i++)for(let j=i+1;j<pins.length;j++){
      const P=pins[i],Q=pins[j],u=minus(Q[0],P[0]),v=minus(Q[1],P[1]);
      const a=plus(times(A,u),times(C,v)),b=plus(times(C,u),times(B,v)),t=div(minus(dist(Q,[0,0]),dist(P,[0,0])),2);
      const lead=a||b;
      lines.push({i,j,a:div(a,lead),b:div(b,lead),t:div(t,lead)});
    }
    const byLine=new Map();
    for(const L of lines){
      const key=[L.a,L.b,L.t].join(',');if(!byLine.has(key))byLine.set(key,[]);byLine.get(key).push([L.i,L.j]);
    }
    for(const [line,edges] of byLine)if(edges.length>=pins.length-(cap-labels.length))freeAxes.push({line,edges});
    for(let h=0;h<lines.length;h++)for(let k=0;k<h;k++){
      const L=lines[h],M=lines[k],det=minus(times(L.a,M.b),times(L.b,M.a));if(!det)continue;
      const x=[div(minus(times(L.t,M.b),times(M.t,L.b)),det),div(minus(times(L.a,M.t),times(M.a,L.t)),det)];
      trial(x,{kind:'cross',i:L.i,j:L.j,k:M.i,l:M.j});
    }
  }
  const all=[...buckets.values()].filter(b=>b.eligible);
  return {p:F.p,z,F,cap,labels,pins,basis,dist,all,freeAxes,nonpins:all.filter(b=>!pins.some(y=>key(y)===key(b.x)))};
}
function grade(cell,maxSize=25,cap=9){
  const {pins,nonpins,labels,dist}=cell,sites=[...pins,...nonpins.map(b=>b.x)], ids=new Map();
  function id(v){if(!ids.has(v))ids.set(v,ids.size);return ids.get(v);}
  const ds=sites.map((s,j)=>sites.slice(0,j).map(t=>id(dist(s,t))));
  const m=new Int16Array(ids.size),sel=pins.map((_,i)=>i),hist={};
  for(const j of sel)for(const c of ds[j])m[c]++;
  function scan(start,size){
    const n=sel.length,r=hist[n]??={boards:0,minRare:100,minPeak:1000};
    r.boards++;let rare=0,peak=0;for(const c of m)if(c){if(c<=n)rare++;peak=Math.max(peak,c);}
    r.minRare=Math.min(r.minRare,rare);r.minPeak=Math.min(r.minPeak,peak);
    if(n>=maxSize)return;
    for(let j=start;j<sites.length;j++){
      let added=0;for(const i of sel)if(m[ds[j][i]]++===0)added++;
      if(size+added<=cap){sel.push(j);scan(j+1,size+added);sel.pop();}
      for(const i of sel)m[ds[j][i]]--;
    }
  }
  scan(pins.length,labels.length);
  return hist;
}
module.exports={candidates,grade,place,chooseField};
