// Squared distances in Q(zeta_t) are represented by exact coefficient vectors,
// reduced modulo Phi_t. Every operation checks JavaScript's exact-integer range.
const moduli={7:[1,1,1,1,1,1,1],8:[1,0,0,0,1],9:[1,0,0,1,0,0,1],
  10:[1,-1,1,-1,1],11:Array(11).fill(1),12:[1,0,-1,0,1],13:Array(13).fill(1),14:[1,-1,1,-1,1,-1,1],15:[1,-1,0,1,-1,1,0,-1,1],16:[1,0,0,0,0,0,0,0,1],17:Array(17).fill(1),18:[1,0,0,-1,0,0,1],19:Array(19).fill(1),20:[1,0,-1,0,1,0,-1,0,1],21:[1,-1,0,1,-1,0,1,0,-1,1,0,-1,1],22:Array.from({length:11},(_,i)=>i%2?-1:1),23:Array(23).fill(1)};
export function verify(n,h) {
 const result={};
 for(const [key,F] of Object.entries(moduli)) {
  const t=Number(key), d=F.length-1;if(t<h||n<t)continue;
  const poly=(v=[])=>{const a=Array(Math.max(d,v.length)).fill(0);v.forEach((x,i)=>a[i]=x);
   for(let k=a.length-1;k>=d;k--){const c=a[k];for(let j=0;j<d;j++)a[k-d+j]-=c*F[j];}
   const b=a.slice(0,d);if(!b.every(Number.isSafeInteger))throw Error('integer overflow');return b;};
  const add=(p,q)=>poly(p.map((v,i)=>v+q[i]));
  const sub=(p,q)=>poly(p.map((v,i)=>v-q[i]));
  const mul=(p,q)=>{const a=Array(2*d-1).fill(0);for(let i=0;i<d;i++)for(let j=0;j<d;j++)a[i+j]+=p[i]*q[j];return poly(a);};
  const zero=poly(),one=poly([1]),eq=(p,q)=>p.every((x,i)=>x===q[i]), z=poly([0,1]), powers=[one];
  for(let i=1;i<=t;i++) powers.push(mul(powers[i-1],z));
  if(!eq(powers[t],one))throw Error('bad cyclotomic power table');
  const Z=i=>powers[(i%t+t)%t];
  const labels=Array.from({length:Math.floor(t/2)},(_,i)=>sub(sub(add(one,one),Z(i+1)),Z(-i-1)));
  let triples=0,consistent=0,centres=0,onUnit=0,elsewhere=0,offSurvive=0,greatest=0;
  const distribution={};
  for(let b=1;b<t;b++)for(let c=b+1;c<t;c++){
   const A=sub(one,Z(-b)), B=sub(one,Z(b)), C=sub(one,Z(-c)), E=sub(one,Z(c));
   const D=sub(mul(A,E),mul(C,B));if(eq(D,zero))throw Error('collinear triple');const DD=mul(D,D);
   const scaled=labels.map(l=>mul(l,DD)),old=new Set(scaled.map(l=>l.join(',')));
   for(let i=0;i<labels.length;i++)for(let j=0;j<labels.length;j++)for(let k=0;k<labels.length;k++){
    triples++;
    const L=sub(labels[j],labels[i]),M=sub(labels[k],labels[i]);
    const U=sub(mul(L,E),mul(M,B)),V=sub(mul(A,M),mul(C,L)), UV=mul(U,V);
    const UD=mul(U,D),VD=mul(V,D),constant=add(DD,UV);
    const spoke=n=>sub(sub(constant,mul(UD,Z(-n))),mul(VD,Z(n)));
    if(!eq(spoke(0),scaled[i]))continue;
    if(!eq(spoke(b),scaled[j])||!eq(spoke(c),scaled[k]))throw Error('elimination mismatch');
    consistent++;
    if(eq(U,zero)&&eq(V,zero)){centres++;continue;}
    if(eq(UV,DD)){onUnit++;continue;}
    elsewhere++;
    let hits=0;const fresh=new Map;
    for(let n=0;n<t;n++){const str=spoke(n).join(',');if(old.has(str))hits++;else fresh.set(str,(fresh.get(str)||0)+1);}
    const largest=[...fresh.values()].sort((a,b)=>b-a).slice(0,Math.floor(n/2)-labels.length);
    const max=hits+largest.reduce((a,b)=>a+b,0);greatest=Math.max(greatest,max);
    distribution[max]=(distribution[max]||0)+1;if(max>=h)offSurvive++;
   }
  }

  result[t]={normalized_triples:triples,consistent,center_presentations:centres,unit_circle_presentations:onUnit,
    other_presentations:elsewhere,maximum_circular_sites_with_ambient_palette_limit:elsewhere?greatest:null,distribution,off_circle_survivors:offSurvive};
 }
 return result;
}
if(typeof process!=='undefined' && process.argv[1]?.endsWith('verify_other_single_polygons.mjs'))console.log(JSON.stringify(verify(Number(process.argv[2]),Number(process.argv[3])),null,2));
