function uniformMixed(Q=1100n,I=1500n) {
 const D=1n<<80n,ceil=(a,b)=>(a+b-1n)/b,lg=n=>BigInt(n.toString(2).length-1);
 function cubeCeil(n){let a=0n,b=1n;while(b**3n<n)b*=2n;while(a+1n<b){const m=(a+b)/2n;if(m**3n<n)a=m;else b=m;}return b;}
 const rows=[];let total=0n;
 for(const a of [1n,2n])for(let k=0;k<=64;k++){
  const H=a*Q*3n**BigInt(k),c=864n*a*a,e=k===0?(a===1n?H:H/2n):(a===1n?2n*H/3n:H/3n);
  const wa=k===0?1n:9n,wb=k===0?1n:4n;
  const geom=ceil(D*wa*(10n+7n*e)*cubeCeil(c*H*H),wb*10n*lg(H-1n)*H*H);
  let excess=0n;for(let i=1n;i<=I;i++){const terms=[[24n,i]];if(a===2n)terms.push([48n*H,(2n*i-1n)*H-1n]);
   for(let [u,v] of terms){if(u>2n*v){u=2n;v=1n;}
    const linear=ceil(D*wa*u,wb*v*H),quartic=ceil(D*wa*27n*u**4n,wb*256n*c*v**4n);excess+=linear<quartic?linear:quartic;
   }}
  const discarded=ceil(D*wa*2n*27n*49n**4n,wb*256n*c*3n*I**3n);
  const charge=geom+excess+discarded;
  rows.push({a:String(a),k,H:String(H),geom:String(geom),excess:String(excess),discarded:String(discarded),charge:String(charge)});total+=charge;
 }
 const remainder=ceil(D*4000n,3n**21n);total+=remainder;
 return {Q:String(Q),I:String(I),denominator:String(D),rows,remainder:String(remainder),numerator:String(total)};
}
export {uniformMixed};
