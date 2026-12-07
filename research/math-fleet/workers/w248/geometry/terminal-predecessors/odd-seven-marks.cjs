/** Exact integral labels for a native strip with arbitrarily long middle shear attachments. */
const S=[0n,-1n,1n,0n],I=[1n,0n,0n,1n],T=e=>[1n,BigInt(e),0n,1n];
function mul(x,y){let [a,b,c,d]=x,[e,f,g,h]=y;return [a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h]}
function key(x){let first=x.find(v=>v!==0n);return (first>0n?x:x.map(v=>-v)).join(',')}
function run(start){
 const lo=-28,hi=28,L=10,h=new Map([[0,I]]),level=new Map(),u=new Map(),points=[];
 const sgn=i=>i%2===0?start:-start;
 const add=(x,d)=>{const k=key(x);if(level.has(k)&&level.get(k)!==d)throw Error('layer inconsistency');level.set(k,d)};
 for(let i=0;i<hi;i++)h.set(i+1,mul(mul(h.get(i),T(sgn(i))),S));
 for(let i=-1;i>=lo;i--)h.set(i,mul(mul(h.get(i+1),S),T(-sgn(i))));
 for(const x of h.values()){add(x,2);add(mul(x,S),1)}
 for(let i=lo;i<hi;i++){let v=mul(h.get(i+1),T(sgn(i)));u.set(i,v);add(v,1);add(mul(v,S),0);
   const attached=[];for(let k=1;k<=L;k++){v=mul(v,T(sgn(i)));add(v,1);add(mul(v,S),0);attached.push(v)}
   points.push([i,attached]);
 }
 function test(x,e){for(const mark of [T(e),S,T(-e),S,T(e),S,T(-e)]){x=mul(x,mark);if(!level.has(key(x)))return false}return true}
 let highs=0,escapes=0,extras=0;
 for(let i=-20;i<=20;i++){if(!test(h.get(i),sgn(i)))throw Error('high chain');highs++;
   const x=u.get(i);if(test(x,1)||test(x,-1))throw Error('escape retained');escapes++}
 for(const [i,attached]of points)if(Math.abs(i)<=20)for(const v of attached){if(test(v,1)||test(v,-1))throw Error('attached middle retained');extras++}
 return {start,positions:level.size,highs,escapes,extra_middle_trials:extras};
}
console.log(JSON.stringify([run(1),run(-1)]));
