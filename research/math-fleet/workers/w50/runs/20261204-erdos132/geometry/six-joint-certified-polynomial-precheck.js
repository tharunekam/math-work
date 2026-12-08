// Degree-preserving modular prechecks with exact characteristic-zero fallback.
// No root is discarded purely from an unattested change of degree.
const modp=65521,mod=x=>(x%modp+modp)%modp;
const iv=new Int32Array(modp);iv[1]=1;for(let i=2;i<modp;i++)iv[i]=mod(-Math.floor(modp/i)*iv[modp%i]);for(let i=1;i<modp;i++)if(mod(i*iv[i])!==1)throw Error("prime inverse");
const tr=a=>{while(a.length&&!a.at(-1))a.pop();return a;};
function pgcd(x,y){x=x.slice();y=y.slice();while(y.length){const v=iv[y.at(-1)];while(x.length>=y.length){const k=x.length-y.length,c=mod(x.at(-1)*v);for(let j=0;j<y.length;j++)x[k+j]=mod(x[k+j]-c*y[j]);tr(x);}[x,y]=[y,x];}return x.length?x.map(c=>mod(c*iv[x.at(-1)])):[];}
function fastRing(R,order){const rational=typeof R.one==='bigint',dim=rational?1:R.one.length;
 const {plus,minus,times,shift,scale,primitive,quo,pack}=R;
 const root=(()=>{for(let x=1;x<modp;x++){let t=1;for(let j=1;j<=order;j++){t=mod(t*x);if(t===1){if(j===order)return x;break;}}}throw Error("prime lacks primitive root");})();
 const val=a=>rational?Number(a%BigInt(modp)):a.reduceRight((v,x)=>mod(v*root+Number(x%BigInt(modp))),0),mem=new WeakMap(),pc=a=>{if(mem.has(a))return mem.get(a);const v=tr(a.map(x=>mod(val(x))));mem.set(a,v);return v;};
 const sc=(x,v)=>scale(x,v),lead=s=>rational?s:[s,...Array(dim-1).fill(0n)];
 function divExact(A,B){const a=A.slice();let k=a.length-B.length;if(k<0)return false;
   const lc=B.at(-1);const l=rational?lc:lc.slice(1).some(x=>x)?0n:lc[0];if(!l)return false;
   for(;k>=0;k--){if(a.length<B.length)break;const z=a[k+B.length-1];if(!z)continue;
    if(rational){if(z%l)return false;const c=z/l;if(c)for(let j=0;j<B.length;j++)a[k+j]-=c*B[j];}
    else{if(z.some(c=>c%l))return false;const c=z.map(x=>x/l);if(c.some(v=>v))for(let j=0;j<B.length;j++){const p=R.multiply(c,B[j]);a[k+j]=a[k+j].map((v,i)=>v-p[i]);}}}
   return a.every(x=>rational?x===0n:x.every(v=>v===0n));}
 function gcd(a,b){if(!a.length)return primitive(b);if(!b.length)return primitive(a);if(a.length===1||b.length===1)return [R.one];const aa=pc(a),bb=pc(b);
   if(aa.length===a.length||bb.length===b.length){const g=pgcd(aa,bb);if(g.length===1)return [R.one];
    if(g.length>1){if(g.length===a.length&&divExact(b,a))return primitive(a);if(g.length===b.length&&divExact(a,b))return primitive(b);
     for(const l of [1,2,3,4,5,6,8,12,16]){const q=g.map(x=>{const y=mod(x*l);return lead(BigInt(y>modp/2?y-modp:y));});
      if(divExact(a,q)&&divExact(b,q))return primitive(q);}}
   }return R.gcd(a,b);}
 function without(a,b){if(!a.length)return [];let P=primitive(a);while(P.length>1){const z=gcd(P,b);if(z.length<=1)break;P=quo(P,z);}return P;}
 return {...R,gcd,without};}

module.exports={fastRing};
