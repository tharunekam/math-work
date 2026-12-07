// Run node fixed-sum-parity.mjs. The small good-prime table is recomputed.
const target=210768n;
const fibers=[[-439746n,-79864n,571748n],[26069n,-545679n,-359882n],[105933n,-465815n,-519610n]];
function ord2(x){if(x===0n)return Infinity;let k=0;while(x%2n===0n){x/=2n;k++;}return k;}
function check(b,ctx){if(!b)throw Error(ctx);}
function group(j,r,z){
  const k=ord2(6n*j),h=Math.floor(k/2),a=2n**BigInt(h),s=6n*j/(a*a),c=target-2n*j**3n+2n*j;
  const X=-s*z,Y=a*s*s*r,A=-s*s,B=s**3n*c;
  check(Y*Y===X**3n+A*X+B,'point');
  const items=[];
  for(let p=5;p<60;p++){
    let prime=true;for(let i=2;i*i<=p;i++)if(p%i===0)prime=false;
    if(!prime)continue;
    const pp=BigInt(p),mod=x=>Number((x%pp+pp)%pp);
    if(!mod(4n*A**3n+27n*B**2n))continue;
    const squares=new Int32Array(p);for(let i=0;i<p;i++)squares[i*i%p]++;
    let card=1;for(let i=0;i<p;i++)card+=squares[mod(BigInt(i)**3n+A*BigInt(i)+B)];
    items.push([p,card]);
  }
  const gcd=(u,v)=>v?gcd(v,u%v):u;
  const common=items.reduce((a,[p,n])=>gcd(a,n),0);
  check(common===1,'torsion gcd');
  const num=(X*X-A)**2n-8n*B*X,den=4n*Y*Y;
  const predicted=h+ord2(r)+1;
  check(ord2(num)-ord2(den)===-2*predicted,'even depth');
  return{j:String(j),r:String(r),z:String(z),h,e:k%2,model:[String(A),String(B)],
         point:[String(X),String(Y)],doubleDepth:predicted,goodOrders:items,torsionBound:common};
}
for(let j=-100;j<=100;j++){if(!j)continue;const J=BigInt(j);
  const k=ord2(6n*J),h=Math.floor(k/2),a=2n**BigInt(h),s=6n*J/(a*a),c=target-2n*J**3n+2n*J;
  for(let z=-32;z<=32;z++)for(let r=1;r<=20;r++){
    const Z=BigInt(z),R=BigInt(r),X=-s*Z,Y=a*s*s*R;
    const nu=(X*X+s*s)**2n-8n*(s**3n*c)*X,dd=4n*Y*Y;
    const dep=h+ord2(R)+(z%2===0?1:0);
    check(ord2(nu)-ord2(dd)===-2*dep,'formal valuation');
  }
}
console.log(JSON.stringify({n:8782,formulaTests:200*65*20,
  theorem:'An even-z point and an eligible odd-z point force mod-2 Mordell-Weil dimension at least two.',
  fibers:fibers.map(a=>group(...a))},null,2));
