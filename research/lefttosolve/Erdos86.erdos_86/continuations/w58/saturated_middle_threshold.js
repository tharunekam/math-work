"use strict";

function check(test, message) { if (!test) throw new Error(message); }
function pop(z) {
  z-=(z>>>1)&0x55555555;
  z=(z&0x33333333)+((z>>>2)&0x33333333);
  return (((z+(z>>>4))&0x0f0f0f0f)*0x01010101)>>>24;
}
function parity(z) { return pop(z)&1; }
function design(a) {
  const nx=4*a,k=6*a,n=k+1,old=(1<<k)-1,selector=1<<k,all=old|selector;
  const X=(1<<nx)-1,Y=old^X;
  const M=Array.from({length:2*a},(_,h)=>1<<(2*h)).reduce((s,b)=>s|b,0), Z=X^M;
  const first=[],second=[],ys=[];
  for(let i=6;i<nx;i+=2){first.push(i);second.push(i+1);}
  for(let i=nx;i<k;i++)ys.push(i);
  const hardMask=Array(k).fill(0), hardPhase=Array(k).fill(0), triples=[];
  for(let z=0;z<2*a-3;z++){
    const group=z<a-1?ys:first;
    const p=group.shift(),q=group.shift(),r=second.shift();
    const mask=old^(1<<p)^(1<<q)^(1<<r);
    hardMask[p]=mask;hardMask[q]=mask;hardPhase[q]=1;hardMask[r]=old^(1<<r);
    triples.push([p,q,r]);
  }
  check(first.length===1&&ys.length===2&&second.length===0,"leftover axes");
  ys.forEach(j=>hardMask[j]=old^(1<<j));
  hardMask[first[0]]=old^(1<<first[0])^(1<<ys[0]);
  const planted=triples.flat().reduce((s,i)=>s|(1<<i),0);
  const bad=[0,Y,M,Y^M],good=[0,Y,Z,Y^Z];
  function star(x) {
    let result=parity(x&old)?0:selector;
    const hard=!!(x&selector),yp=parity(x&Y);
    let p=0,w=0;
    for(let h=0;h<2*a;h++){
      p+=parity((x>>(2*h))&3);
      w^=(x>>(2*h+1))&1;
    }
    const phi=((p*(p-1)/2)&1)^w;
    for(let i=0;i<6;i++){
      const pair=i>>1;
      const flag=parity((x>>(2*((pair+1)%3)))&3)^(i&1)^(hard?+(pair===0):yp);
      if(flag)result|=1<<i;
    }
    for(let i=6;i<k;i++){
      const keep=hard?1^parity(x&hardMask[i])^hardPhase[i]:
        i<nx?(p&1)^parity((x>>(2*(i>>1)))&3)^(i&1):
        phi^yp^((x>>i)&1);
      if(keep)result|=1<<i;
    }
    return result;
  }
  function child(x,slot,original){
    if(x&selector)return original;
    const flip=(slot&1)?Y:0,transverse=parity(x&old)?(old^x):x;
    return (original&~Y)|((transverse^flip)&Y);
  }
  return {a,n,k,nx,old,all,selector,Y,M,Z,planted,bad,good,triples,star,child};
}

function fullCensus(a) {
  const D=design(a),{n,k,old,all,selector,Y,planted,bad,good}=D,V=1<<n;
  const H=new Uint32Array(V), out=Array.from({length:4},()=>new Uint32Array(V));
  const high=new Uint32Array(V),half=new Uint32Array(V);
  const rows=Array(n).fill(0),childRows=Array.from({length:4},()=>Array(n).fill(0));
  for(let x=0;x<V;x++)H[x]=D.star(x);
  let editUnits=0,edges=0,omitted=0;
  for(let x=0;x<V;x++){
    const load=bad.map(t=>H[x^t]),centered=good.map(t=>H[x^t]);
    const modes=load.reduce((p,q)=>p^q), one=load.reduce((p,q)=>p|q), four=load.reduce((p,q)=>p&q);
    const midOne=centered.reduce((p,q)=>p|q), midFour=centered.reduce((p,q)=>p&q);
    check(modes===0 && centered.reduce((p,q)=>p^q)===0,"even physical counts");
    const extreme=selector|((x&selector)?planted:0);
    check(((one^four)^all)===extreme && (four&extreme)===(H[x]&extreme),
      "bad tuple: exactly the prescribed extremes");
    check(((midOne^midFour)^all)===selector&&(midFour&selector)===(H[x]&selector),
      "good tuple: only the selector is an extreme");
    high[x]=four;half[x]=one;
    for(let u=0;u<4;u++)out[u][x]=D.child(x,u,load[u]);
    for(let i=0;i<n;i++)if(!(x&(1<<i))){
      const bit=1<<i;
      const flag=(H[x]>>i)&1;
      check(flag===((H[x^bit]>>i)&1),"unoriented input edge");
      rows[i]+=flag;edges++;
      if(!flag) {
        let common=H[x]&H[x^bit],witness=false;
        while(common){const b=common&-common;if(H[x^b]&bit){witness=true;break;}common^=b;}
        check(witness,"ordinary saturation");omitted++;
      }
      const c=load.reduce((s,mask)=>s+((mask>>i)&1),0);
      const cp=centered.reduce((s,mask)=>s+((mask>>i)&1),0);
      editUnits+=Math.abs(c-cp);
      let sum=0;
      for(let u=0;u<4;u++){const val=(out[u][x]>>i)&1;childRows[u][i]+=val;sum+=val;}
      check(c===sum,"exact four-child exchange");
    }
  }
  let faces=0, full=0, empty=0, correct=0, fourDefect=0,twoDefect=0;
  const ch=Array.from({length:4},()=>Array(5).fill(0));
  const weight=[0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4];
  const prediction=Array.from({length:16},(_,m)=>{
    const b=[0,1,2,3].map(j=>(m>>j)&1);
    return +(b[0]===(b[2]^b[3]))+ +(b[1]===(b[2]^b[3]))+
      +(b[2]===(b[0]^b[1]))+ +(b[3]===(b[0]^b[1]));
  });
  for(let x=0;x<V;x++)for(let i=0;i<n;i++)if(!(x&(1<<i)))for(let j=0;j<i;j++)if(!(x&(1<<j))){
    const xi=x^(1<<i),xj=x^(1<<j);
    const index=field=>((field[x]>>i)&1)|(((field[xj]>>i)&1)<<1)|
      (((field[x]>>j)&1)<<2)|(((field[xi]>>j)&1)<<3);
    const code=index(H),w=weight[code];
    correct+=prediction[code];empty+=+(w===0);full+=+(w===4);faces++;
    const abs=Math.abs(2*(weight[index(high)]+weight[index(half)])-8);
    if(abs===4)fourDefect++;else if(abs===2)twoDefect++;else check(abs===0,"no further defect type");
    for(let u=0;u<4;u++)ch[u][weight[index(out[u])]]++;
  }
  const t=D.triples.length,C=n*(n-1)/2;
  check(rows.every(s=>s===V/4)&&childRows.every(row=>row.every(s=>s===V/4)),"directional counts");
  check(full===0 && empty*8*C===faces*(D.nx-6)*(2*a),"parent vacancy formula");
  check(ch.every(h=>h[0]+h[4]===0),"coverage in all four children");
  check(correct===2*faces+4*empty,"one-copy derivative accuracy");
  check(fourDefect*C===t*faces&&twoDefect*C===3*t*faces,"exact rare face defects");
  check(editUnits*n===3*t*edges,"distance to the nearest middle profile");
  return {a,n,t,physicalEdges:edges,missingEdgesWithDetours:omitted,sourceSquares:faces,
    sourceEmpty:empty,sourceFull:full,correctDerivativeFlags:correct,totalDerivativeFlags:4*faces,
    defects:{magnitudeTwo:twoDefect,magnitudeFour:fourDefect},editUnits,childFaceHistograms:ch};
}

function sampled(a,samples) {
  const D=design(a),V=1<<D.n;
  let state=8134142;
  const draw=m=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return Math.floor(m*state/2**32);};
  let observedEmpty=0, detours=0;
  for(let z=0;z<samples;z++){
    const x=draw(V),i=draw(D.n);let j=draw(D.n-1);if(j>=i)j++;
    const di=1<<i,dj=1<<j;
    const h=D.star(x),hi=D.star(x^di), hj=D.star(x^dj);
    const w=+!!(h&di)+ +!!(h&dj)+ +!!(hi&dj)+ +!!(hj&di);
    check(w<4,"sampled square-free flag");observedEmpty+=+(w===0);
    if(!(h&di)){
      let pro=h&hi,found=false;
      while(pro){const b=pro&-pro;if(D.star(x^b)&di){found=true;break;}pro^=b;}
      check(found,"sampled detour");detours++;
    }
    for(const [group,isGood] of [[D.bad,false],[D.good,true]]){
      const loads=group.map(t=>D.star(x^t));
      const want=(i===D.k||(!isGood&&(x&D.selector)&&(D.planted&di)))?4*+!!(h&di):2;
      check(loads.reduce((s,m)=>s+ +!!(m&di),0)===want,"sampled exact class of a physical load");
    }
  }
  return {a,n:D.n,samples,observedEmpty,detours};
}

console.log(JSON.stringify({full:[fullCensus(2),fullCensus(3)],samples:[sampled(4,25000)]},null,2));
