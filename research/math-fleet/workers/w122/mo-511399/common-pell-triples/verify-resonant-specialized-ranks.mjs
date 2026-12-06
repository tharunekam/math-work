import {factor,root} from '../projective-grids/complete-three-fibers.mjs';

function localSelmer(abc,Nfactor){
 const a=abc.map(BigInt),roots=[-a[1]*a[2],-a[0]*a[2],-a[0]*a[1]],bad=[...new Set([...abc,...abc.flatMap((u,i)=>abc.slice(i+1).map(v=>v-u))].flatMap(q=>Nfactor(q).map(([p])=>p)).concat([2]))].sort((a,b)=>a-b),cs=[-1,...bad],width=2*cs.length,basis=[],all=[];
 function pv(v,p){let n=0;while(v%p===0n){v/=p;n++;}return n}
 function pow(a,k,p){let x=1n;while(k){if(k&1n)x=x*a%p;a=a*a%p;k>>=1n}return x}
 const dot=(v,w)=>{let k=v&w,d=0;while(k){d^=1;k&=k-1}return d};
 function put(x,b,w){for(let i=0;i<w;i++)if(x>>BigInt(i)&1n){if(b[i])x^=b[i];else{b[i]=x;return true}}return false}
 for(let p of [0,...bad]){const P=BigInt(p),n=p===0?1:p===2?3:2,dim=p===0?1:p===2?3:2,lb=[],gens=[],witness=[];
 function cl(v){if(v===0n)throw Error('zero');if(!p)return v<0n?1:0;const t=pv(v,P);v/=P**BigInt(t);const u=(v%P+P)%P;if(p>2)return ((t&1)<<1)|(pow(u,(P-1n)/2n,P)===1n?0:1);
 let s=Number((v%8n+8n)%8n);return (t&1)<<2|(s===3||s===5?2:0)|(s===3||s===7?1:0);}
 function candidate(X,d){const sig=d.map(cl);if(sig[0]^sig[1]^sig[2])return;let y=sig[0]|sig[1]<<n;if(put(BigInt(y),lb,2*n)){gens.push(y);witness.push(String(X))}}
 for(let i=0;i<3;i++){let d=roots.map(v=>roots[i]-v);d[i]=d[(i+1)%3]*d[(i+2)%3];candidate('T'+i,d)}
 if(p===0){let X=(roots[0]+roots[1])/2n;candidate(X,roots.map(v=>X-v));}else{let maxi=Math.max(...[roots[0]-roots[1],roots[0]-roots[2],roots[1]-roots[2]].map(r=>pv(r,P)));outer:for(let e=0;e<=maxi+8;e++)for(let r of [0n,...roots])for(let t=1;t<65;t++)for(let sign of [1n,-1n]){if(gens.length===dim)break outer;let X=r+P**BigInt(e)*BigInt(t)*sign,d=roots.map(v=>X-v);if(d.every(v=>v!==0n))candidate(X,d);}}
 if(gens.length!==dim)throw Error('local generation at '+p+': '+gens.length+' vs '+dim);const cols=[...cs.map(x=>cl(BigInt(x))),...cs.map(x=>cl(BigInt(x))<<n)],ind=[];
 for(let z=1;z<1<<(2*n);z++)if(gens.every(v=>dot(z,v)===0)){let m=0n;cols.forEach((v,i)=>{if(dot(z,v))m|=1n<<BigInt(i)});if(put(m,basis,width))ind.push(String(m))}all.push({p,gens,witness,ind});}
 return {abc,primes:bad,width,binaryRank:basis.filter(Boolean).length,rankUpper:width-basis.filter(Boolean).length-2,locals:all};
}

function lower3(abc,marks,root,limit=400){const [a,b,c]=abc.map(BigInt),A0=a*b*c,rs=[-b*c,-a*c,-a*b],M=[0n,...marks.map(BigInt)],points=M.map(x=>{let y=root((1n+a*x)*(1n+b*x)*(1n+c*x));if(y*y!==(1n+a*x)*(1n+b*x)*(1n+c*x))throw Error('off-curve');return [A0*x,A0*y]});let triple=null;const all=[];for(let i=0;i<M.length;i++)for(let j=i+1;j<M.length;j++)for(let k=j+1;k<M.length;k++)all.push({ix:[i,j,k],left:Array.from({length:26},(_,h)=>h+1),w:[]});let torsion=null;for(let p=5;p<=limit;p+=2){if(Array.from({length:Math.floor(Math.sqrt(p))-1},(_,i)=>i+2).some(q=>p%q===0))continue;const m=x=>(x%p+p)%p,r=rs.map(q=>m(Number(q%BigInt(p))));if(new Set(r).size!==3)continue;const aa=m(-r.reduce((x,y)=>x+y,0)),bb=m(r[0]*r[1]+r[1]*r[2]+r[2]*r[0]);const sq=new Map();for(let y=0;y<p;y++){let v=m(y*y);if(!sq.has(v))sq.set(v,[]);sq.get(v).push(y)}let E=[null];for(let x=0;x<p;x++){let val=m(m((x-r[0])*(x-r[1]))*(x-r[2]));for(let y of sq.get(val)??[])E.push([x,y])}if(E.length%3!==0){torsion??={p,order:E.length};continue}const inv=Array(p).fill(0);inv[1]=1;for(let x=2;x<p;x++)inv[x]=p-Math.floor(p/x)*inv[p%x]%p;const add=(u,v)=>{if(!u)return v;if(!v)return u;if(u[0]===v[0]&&m(u[1]+v[1])===0)return null;const s=u[0]===v[0]?m(m(3*u[0]*u[0]+2*aa*u[0]+bb)*inv[m(2*u[1])]):m((v[1]-u[1])*inv[m(v[0]-u[0])]);let x=m(s*s-aa-u[0]-v[0]);return [x,m(s*(u[0]-x)-u[1])]};const key=x=>x?x[0]*p+x[1]:-1;const cubes=new Set(E.map(x=>key(add(x,add(x,x)))));const P=points.map(pt=>pt.map(z=>m(Number(z%BigInt(p)))));for(let a of all){if(!a.left.length)continue;let left=a.left.filter(n=>{let x=null;for(let i=0;i<3;i++)for(let j=0;j<Math.floor(n/3**i)%3;j++)x=add(x,P[a.ix[i]]);return cubes.has(key(x))});if(left.length!==a.left.length)a.w.push({p,order:E.length,remaining:left.length});a.left=left;if(!left.length&&torsion){triple=a;break}}if(triple)break}if(!triple){triple=all.find(a=>!a.left.length&&torsion)}if(!triple)return null;return {points:triple.ix.map(i=>String(M[i])),witnesses:triple.w,no3Torsion:torsion}}

const inputs=[[19,[40,71,28922671],["9","2544","10184","16646440800"]],[62,[427,759,35409105994],["9","27312","109256","20394152369760"]],[100,[1111,1975,623949824086],["9","71088","284360","359384989604448"]],[143,[2272,4039,5336894980519],["9","145392","581576","3074009226895200"]],[181,[3640,6471,21947650331071],["9","232944","931784","12641738058127200"]],[224,[5575,9911,78855164841286],["9","356784","1427144","45420320348588640"]],[262,[7627,13559,201912247365994],["9","488112","1952456","116300977962008160"]],[305,[10336,18375,502531307068711],["9","661488","2645960","289457157719646048"]],[343,[13072,23239,1016562797362519],["9","836592","3346376","585538771484200800"]],[386,[16555,29431,2064893302360906],["9","1059504","4238024","1189376297031704160"]],[424,[19975,35511,3627201543210886],["9","1278384","5113544","2089264820321094240"]],[467,[24232,43079,6475602451801519],["9","1550832","6203336","3729942202032916320"]]];
const rows=inputs.map(([T,abc,marks])=>{
 const upper=localSelmer(abc,factor), witness3=lower3(abc,marks,root);
 if(!witness3) throw Error('Three independent marked points were not certified at '+T);
 return {T,...upper,rankLower:3,witness3};
});
console.log(JSON.stringify(rows,null,2));
