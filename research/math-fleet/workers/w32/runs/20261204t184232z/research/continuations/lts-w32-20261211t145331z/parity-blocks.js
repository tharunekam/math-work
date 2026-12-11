function runAll(){
const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c], norm=([a,b])=>a*a+b*b, gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a}, prime=p=>{if(p<2)return false;for(let j=2;j*j<=p;j++)if(p%j===0)return false;return true}, ps=(start,n)=>{let a=[];for(let p=start;a.length<n;p++)if(p%4===1&&prime(p))a.push(p);return a}, factor=p=>{for(let x=1;x*x<p;x+=2){let y=Math.sqrt(p-x*x);if(Number.isInteger(y)&&y%2===0)return [BigInt(x),BigInt(y)]}throw Error("factor")}, bc=x=>{let n=0;for(;x;x&=x-1)n++;return n}, check=(x,msg)=>{if(!x)throw Error(msg)};
function test(r,groups,L,mode){
const m=(1<<r)-1,g=groups.length,b=g*L,rows=groups.flatMap(e=>Array.from({length:L},()=>e));rows.push(null);const N=rows.length*m,P=[...ps(5,Math.floor(N/2)),...ps(1009,N-Math.floor(N/2))],Q=P.reduce((a,p)=>a*BigInt(p),1n),F=P.map(factor),A=[],B=[],TA=[],TB=[],sig=new Map(),all=(1n<<BigInt(N))-1n;let radius=0n;
for(let t=0;t<(1<<b);t++){
let ev=true,od=true;for(let h=0;h<g;h++){const z=bc((t>>(h*L))&((1<<L)-1))%2;ev&&=z===0;od&&=z===1}
if(mode==="global"){let allowed=true;for(let h=1;h<g;h++)allowed&&=((t>>(h*L))&1)===0;ev=allowed&&bc(t)%2===0;od=allowed&&bc(t)%2===1}
if(!ev&&!od)continue;if(ev)TA.push(t);if(od)TB.push(t);
for(let a=0;a<(1<<r);a++){let z=[1n,0n],pos=0n,neg=0n;for(let k=0;k<N;k++){let i=Math.floor(k/m),j=k%m+1;const [x,y]=F[k],mask=1n<<BigInt(k);if(i<b&&rows[i][(t>>i)&1]===j)z=mul(z,[BigInt(P[k]),0n]);else if(bc(a&(mode==="basis"?1<<((j-1)%r):j))%2){z=mul(z,[x,-y]);neg|=mask}else{z=mul(z,[x,y]);pos|=mask}}let nn=norm(z);if(nn>radius)radius=nn;if(ev)A.push({z,pos,neg});if(od)B.push({z,pos,neg})}
}
const n=A.length;check(n===B.length&&n===(1<<r)*2**(b-g),"balanced");check(radius<Q**4n,"subperiod");let maxsig=0;for(const t of TA)for(const u of TB){let k=(t&~u)+":"+(u&~t);let v=(sig.get(k)||0)+1;sig.set(k,v);maxsig=Math.max(maxsig,v)}
if(mode!=="global")check(maxsig<=TA.length/2**g,"signature cap");
const ax=A.map(({z})=>[(z[0]-1n)/2n,z[1]/2n]),bx=B.map(({z})=>[(-z[0]-1n)/2n,-z[1]/2n]),coord=new Set([...ax,...bx].map(x=>x.join(",")));check(coord.size===2*n,"distinct coordinates");
const K=new Set(),S=new Map();let G=0n,minA=n,minB=n;for(const a of A){let pin=new Set();for(const c of B){let d=norm([a.z[0]+c.z[0],a.z[1]+c.z[1]])/4n;check(d>0n,"positive");K.add(d);pin.add(d);G=gcd(G,d);let s=all^((a.pos&c.neg)|(a.neg&c.pos));if(!S.has(s))S.set(s,P.reduce((v,p,k)=>s&(1n<<BigInt(k))?v*BigInt(p):v,1n));check(gcd(d,Q)===S.get(s),"support")}minA=Math.min(minA,pin.size)}
const R=new Set(),an=ax.map(norm),bn=bx.map(norm);for(let j=0;j<n;j++){let pin=new Set();for(let i=0;i<n;i++){let d=an[i]+bn[j]-2n*(ax[i][0]*bx[j][0]+ax[i][1]*bx[j][1]);check(K.has(d),"replay");R.add(d);pin.add(d)}minB=Math.min(minB,pin.size)}check(R.size===K.size,"replay all");
let supportFormula=0;for(let a=0;a<(1<<r);a++){let c=1;for(const [u,v] of groups){let h=bc(a&(mode==="basis"?1<<((u-1)%r):u))%2+bc(a&(mode==="basis"?1<<((v-1)%r):v))%2;c*=h===0?1:h===1?2**L-1:(3**L-1)/2}supportFormula+=c}if(mode!=="global")check(S.size===supportFormula,"support formula");
return {r,groups,L,mode,n,K:K.size,supports:S.size,supportFormula:mode==="global"?null:supportFormula,signatureClasses:sig.size,maxSignatureTypes:maxsig,typeCount:TA.length,gcd:G.toString(),targetGcd:gcd(G,Q).toString(),radius2:radius.toString(),minA,minB,completeEdges:n*n,replayEdges:n*n,supportChecks:n*n}
}
let results=[];for(let [r,groups,L] of [[2,[[1,2],[1,3]],3],[2,[[1,2],[1,3],[2,3]],3],[2,[[1,2],[1,3]],4],[3,[[1,2],[3,4]],3],[2,[[1,2]],7]])for(let mode of ["blocks","basis","global"])results.push(test(r,groups,L,mode));return results
}
console.log(JSON.stringify(runAll(),null,2));
