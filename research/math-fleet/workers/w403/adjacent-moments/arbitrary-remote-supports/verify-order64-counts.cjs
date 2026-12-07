'use strict';
function factorialBounds(limit) {
  const lo = [], hi = []; let l = 1n, u = 1n;
  for (let n=0; n<=limit; n++) {
    if (n) {
      l*=BigInt(n); u*=BigInt(n);
      const shift=BigInt(Math.max(0,u.toString(2).length-95));
      l >>= shift; u=(u+(1n<<shift)-1n)>>shift;
    }
    lo.push(l); hi.push(u);
  }
  return {lo,hi};
}
function containsPower(ln,ld,hn,hd) {
  let k=ln.toString(2).length-ld.toString(2).length;
  const ge=(n,d,t)=>t>=0?(d<<BigInt(t))>=n:d>=(n<<BigInt(-t));
  if (!ge(ln,ld,k)) k++;
  return k>=0 ? (hd<<BigInt(k))<=hn : hd<=(hn<<BigInt(-k));
}
function filter(cap=155808) {
 const F=factorialBounds(2*cap+2), viable=[];
 const product=(lo,hi)=>{let v=1n;for(let i=lo;i<=hi;i++)v*=BigInt(i);return v;};
 const quadraticSurvivors=[];
 let P=product(3,67), b=0, Q=128n*product(3,63), close=0, closePairs=[];
 for(let c=2;c<=cap;c+=2) {
  if(c!==2) P=P*BigInt(c+64)*BigInt(c+65)/BigInt(c-1)/BigInt(c);
  const C=16n*BigInt(c);
  while(Q*C<(C-1n)*P){
   Q=Q*BigInt(b+64)*BigInt(b+65)/BigInt(b+3)/BigInt(b+4);b+=2;
  }
  let Bq=Q;
  for(let v=b;v<=2*c-1;v+=2) {
    const B=16n*BigInt(v+2);
    if(Bq*(B-1n)>B*P)break;
    close++; closePairs.push([c,v]);
    const C2=16n*BigInt(c)**2n, B2=16n*BigInt(v+2)**2n;
    if(Bq*C2>=P*(C2-130n) && Bq*(B2-122n)<=P*B2) quadraticSurvivors.push([c,v]);
    if(containsPower(F.lo[v+2]*(C-1n),2n*F.hi[c]*C,F.hi[v+2]*B,2n*F.lo[c]*(B-1n)))viable.push([c,v]);
    Bq=Bq*BigInt(v+64)*BigInt(v+65)/BigInt(v+3)/BigInt(v+4);
  }
 }
 return {cap,close,viable,closePairs,quadraticSurvivors};
}
module.exports={filter,containsPower};

if(require.main===module) console.log(JSON.stringify(filter()));
