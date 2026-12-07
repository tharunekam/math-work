function replay(){
 const W=360360,M0=3603600,M=M0*17*19*31,L=M0/7;
 const mod=(x,m)=>(x%m+m)%m;
 function gcd(x,y){while(y){let t=x%y;x=y;y=t}return Math.abs(x)}
 function pow(x,e,p){let v=1;x=mod(x,p);for(;e>0;e=Math.floor(e/2)){if(e%2)v=v*x%p;x=x*x%p}return v}
 const f=(t,a,p)=>mod(2*pow(5460*pow(13,t,p),t-1,p)+2*pow(a,6,p)-2,p);
 const ok=(t,m)=>gcd(t,m)===1&&t%10===9&&[2,9].includes(t%11)&&pow(t,6,13)===1;
 const add=(m,k,v=1)=>m.set(k,(m.get(k)||0)+v);
 const base=new Map();
 // Factor off the independent factor 7: there are exactly six coprime lifts.
 for(let t=1;t<L;t++) if(ok(t,L)) add(base,[t%16,t%18,t%30,mod(2*pow(t,6,25)-2,25)].join(","),6);
 const weights=new Map();
 function image(e,p){const z=new Map();for(let a=1;a<p;a++)add(z,f(e,a,p));return z}
 for(const [s,c] of base){const [e,h,k,b]=s.split(",").map(Number);
 for(const [x,cx] of image(e,17)) for(const [y,cy] of image(h,19)) for(const [z,cz] of image(k,31))add(weights,[b,x,y,z].join(","),c*cx*cy*cz)}
 const sortCells=(a,b)=>{a=a.split(",").map(Number);b=b.split(",").map(Number);for(let i=0;i<a.length;i++)if(a[i]!==b[i])return a[i]-b[i];return 0};
 const inv=(x,p)=>{for(let i=1;i<p;i++)if(mod(x*i,p)===1)return i;throw Error("inverse")};
 function crt(a,m,b,p){return a+m*mod((b-a)*inv(m,p),p)}
 function endpoint(s){let [b,x,y,z]=s.split(",").map(Number);
 let a=2*W*mod((b/5)*inv(2*W/5,5),5),m=M0;
 for(const [k,p] of [[x,17],[y,19],[z,31]]){a=crt(a,m,k,p);m*=p}return a}
 const factors=[2,3,5,7,11,13,17,19,31],cache=new Map();
 function tau(d){if(cache.has(d))return cache.get(d);let q=d,v=1;for(const p of factors){let e=1;while(q%p===0){q/=p;e++}v*=e}if(q!==1)throw Error("bad gcd factor");cache.set(d,v);return v}
 const first=new Map(),surv=new Map(),r19=new Map();let checks=0;const bound=2*tau(M)-3;
 for(const s of [...weights.keys()].sort(sortCells)){let a=endpoint(s),j=1;
 for(;j<=bound;j++){checks++;if(2*tau(gcd(a-j,M))>j+2){add(first,j,weights.get(s));break}}
 if(j>bound){surv.set(s,weights.get(s));add(r19,+s.split(",")[2],weights.get(s))}}
 const shift={7:7,11:30,14:14,15:15};
 function isprime(p){if(p<2)return false;for(let d=2;d*d<=p;d++)if(p%d===0)return false;return true}
 const ps=[];for(let p=37;p<1000;p++)if(M0%(p-1)===0&&gcd(p,M)===1&&isprime(p))ps.push(p);
 const pending=new Set(surv.keys()),seeds=new Map(),pcounts=new Map();
 for(let t=1;t<M0&&pending.size;t++){if(!ok(t,M0))continue;
 let b25=mod(2*pow(t,6,25)-2,25);if(![...pending].some(k=>+k.split(",")[0]===b25))continue;
 const roots=[17,19,31].map(p=>{const z=new Map();for(let a=1;a<p;a++)z.set(f(t,a,p),a);return z});
 for(const s of [...pending]){const [b,x,y,z]=s.split(",").map(Number);
 if(b!==b25||!roots[0].has(x)||!roots[1].has(y)||!roots[2].has(z))continue;
 const j=shift[y];for(const p of ps){let a=1;for(;a<p&&f(t,a,p)!==j%p;a++);if(a===p)continue;
 let A=t,m=M0;for(const [q,k] of [[17,roots[0].get(x)],[19,roots[1].get(y)],[31,roots[2].get(z)],[p,a]]){A=crt(A,m,k,q);m*=q}
 if(gcd(A,m)!==1||m!==M*p||f(A,A,p)!==j%p)throw Error("bad seed");
 seeds.set(s,[A,m,p,j]);pending.delete(s);add(pcounts,p);break}}}
 const rows=[...surv].map(([s,v])=>[s.split(",").map(Number),v]);
 const seedrows=[...seeds.keys()].sort(sortCells).map(s=>[s.split(",").map(Number),seeds.get(s)]);
 const sum=m=>[...m.values()].reduce((a,b)=>a+b,0);
 const record={M,M0,base_classes:sum(base),bound,checks,endpoint_cells:weights.size,first_failures:Object.fromEntries(first),groups:base.size,mod19_images:Object.fromEntries([1,5,7,11,13,17].map(e=>[e,[...image(e,19).keys()].sort((a,b)=>a-b)])),parameter_classes:sum(weights),surviving_cells:surv.size,surviving_classes:sum(surv),surviving_mod19_weights:Object.fromEntries(r19),surviving_table:rows};
 const cert={covered:seeds.size,extra_prime_counts:Object.fromEntries(pcounts),seed_table:seedrows,uncovered:[...pending].sort(sortCells).map(k=>k.split(",").map(Number))};
 return {record,cert};
}
function fnv(s){let h=0xcbf29ce484222325n;for(const c of s)h=BigInt.asUintN(64,(h^BigInt(c.charCodeAt(0)))*0x100000001b3n);return h.toString(16).padStart(16,"0")}
const {record,cert}=replay();
const mod19str="{"+Object.keys(record.mod19_images).sort().map(k=>JSON.stringify(k)+":"+JSON.stringify(record.mod19_images[k])).join(",")+"}";
const classification=JSON.stringify(record).replace(JSON.stringify(record.mod19_images),mod19str)+"\n";
const seeds=JSON.stringify(cert)+"\n";
if(fnv(classification)!=="fed11803698e28e8"||fnv(seeds)!=="c8028293acadad70")throw Error("independent replay mismatch");
console.log(JSON.stringify({classification:JSON.parse(classification),seeds:JSON.parse(seeds),classificationFNV:fnv(classification),seedsFNV:fnv(seeds)}));
