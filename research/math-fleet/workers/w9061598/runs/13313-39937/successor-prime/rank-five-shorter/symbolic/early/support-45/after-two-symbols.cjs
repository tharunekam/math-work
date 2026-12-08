function twoSymbolStage(src,first,model) {
 const [kind,w,left,right]=first,j=BigInt(src.j),m=BigInt(w),off=13313n,step=39936n;
 const marks=[13313n,39937n,1238926361552897n,93461639715357977769163558199606896584051237541638188580280321n],floor=22169901989008385n,powers=[2n**3328n,marks[0]**64n,marks[1]**64n,marks[2]**8n,marks[3]**2n,floor*floor],q=k=>j*(off+step*k)-1n,Q=(kind==='sibling'?k=>m*(off+step*k)-1n:k=>m*q(k)-1n),low=BigInt(left),high=BigInt(right),M=1n<<80n;
 let a=4194304n,b=4196191n,tips=[31n,223n,607n];for(const v of src.names.map(BigInt)){a*=v+1n;b*=v;tips=tips.filter(x=>(v+1n)%x!==0n);tips.push(v);}let A=a,B=b;for(const v of powers){A*=v+1n;B*=v;} const f=k=>(q(k)+1n)*(Q(k)+1n),g=k=>q(k)*Q(k),D=k=>B*g(k)-A*f(k);
 const firstTrue=(lo,hi,fn)=>{if(!fn(hi))return hi+1n;while(lo<hi){const mid=(lo+hi)/2n;if(fn(mid))hi=mid;else lo=mid+1n;}return lo;};const lastTrue=(lo,hi,fn)=>{if(!fn(lo))return lo-1n;while(lo<hi){const mid=(lo+hi+1n)/2n;if(fn(mid))lo=mid;else hi=mid-1n;}return lo;};
 const raw=firstTrue(low,high,k=>a*f(k)<b*g(k));const L=raw>high?raw:firstTrue(raw,high,k=>D(k)*M>13n*B*g(k));const o={kind,w,left,right,raw:String(raw),firstK:String(L),pole:raw<L?[String(raw),String(L-1n)]:[],terms:[]};if(L>high)return o;const cap=13n*B*g(L)/D(L);if(cap>=M||cap>=(off+step*L)**2n-1n)throw Error('cutoff unsupported');o.cap=String(cap);
 if(cap<=Q(L))return o;
 const used=tips.filter(t=>j%t===0n||m%t===0n),free=tips.filter(t=>j%t!==0n&&m%t!==0n),gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a;};
 function test(tag,z,c,s){if(s&&gcd(c,s)!==1n)return;const Y=k=>c+s*k;const from=firstTrue(L,high,k=>a*f(k)*(Y(k)+1n)<b*g(k)*Y(k));const end=lastTrue(L,high,k=>D(k)*Y(k)<=13n*B*g(k));if(from>end)return;
 let lo=from,hi=end;
 if(s===0n){hi=lastTrue(lo,hi,k=>Q(k)<Y(k));}else{
 const v0=Y(lo)-Q(lo),v1=Y(hi)-Q(hi);if(v0<=0n&&v1<=0n)return;if(v0<=0n)lo=firstTrue(lo,hi,k=>Y(k)>Q(k));else if(v1<=0n)hi=lastTrue(lo,hi,k=>Y(k)>Q(k));
 }
 if(lo>hi)return;if(Q(lo)>=Y(lo)||Q(hi)>=Y(hi))throw Error('incorrect order');o.terms.push([tag,String(z),String(lo),String(hi)]);}
 for(const Y of model.candidates(src.names.map(BigInt),Q(L)+1n,cap)){if(!used.some(t=>(Y+1n)%t===0n))test('named',Y,Y,0n);}
 const max=(cap+1n)/(off+step*L),odds=[1n];for(const t of marks){const old=odds.slice();for(const x of old)for(let v=x*t;v<=max;v*=t)odds.push(v);}for(const t of free){const old=odds.slice();for(const x of old)if(x*t<=max)odds.push(x*t);}const ms=new Set();for(const x of odds)for(let t=2n*x;t<=max;t*=2n)ms.add(t);
 for(const t of [...ms].sort((a,b)=>a<b?-1:1)){
 if(t%3n===1n)test('from-r',t,t*off-1n,t*step);
 if(kind==='sibling'&&t%3n===2n)test('from-q',t,t*q(0n)-1n,t*j*step);
 if(t%3n===2n)test('from-Q',t,t*Q(0n)-1n,t*m*(kind==='sibling'?1n:j)*step);
 }
 return o;
}
module.exports=twoSymbolStage;
