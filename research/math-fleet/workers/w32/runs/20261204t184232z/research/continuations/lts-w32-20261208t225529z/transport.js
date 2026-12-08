function experiment(){
const blocks=[[5,13,17,29,37,41,53],[1009,1013,1021]],ps=blocks.flat().map(BigInt),q=ps.reduce((a,b)=>a*b,1n),large=ps.slice(7),shield=large.reduce((a,b)=>a*b,1n);
const abs=x=>x<0n?-x:x,gcd=(a,b)=>{a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a};
const N=([x,y])=>x*x+y*y,sub=([a,b],[c,d])=>[a-c,b-d],mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],conj=([a,b])=>[a,-b],dist=(a,b)=>N(sub(a,b)),key=([a,b])=>a+','+b,cmp=(a,b)=>a<b?-1:a>b?1:0;
function factor(p){for(let x=1n;x*x<=p;x++)for(let y=x;y*y+x*x<=p;y++)if(x*x+y*y===p)return [x,y];throw Error('split')}
const fs=ps.map(factor);
function ideal(full,flip){let a=[1n,0n];for(let i=0;i<ps.length;i++)a=mul(a,full.has(ps[i])?[ps[i],0n]:flip.has(ps[i])?conj(fs[i]):fs[i]);return a}
function nearest(target,alpha,z,color,used){
 const den=N(alpha),w=mul(target,conj(alpha)),floor=(a,b)=>a>=0n?a/b:-((-a+b-1n)/b),x=floor(w[0],den),y=floor(w[1],den);
 let best=null,ds=null;
 for(let i=-6n;i<=7n;i++)for(let j=-6n;j<=7n;j++){const v=mul(alpha,[x+i,y+j]);if(N(v)%2n!==BigInt(color)||gcd(q,gcd(...v))!==z||used.has(key(v)))continue;
 const d=dist(v,target);if(ds===null||d<ds||d===ds&&(v[0]<best[0]||v[0]===best[0]&&v[1]<best[1])){best=v;ds=d}}
 if(!best)throw Error('nearest '+z+' '+color+' '+key(target));used.add(key(best));return best;
}
function build(m,mode){
 const ref=ideal(new Set(mode==='shielded'?large:[]),new Set()),cells=[[],[]],used=new Set();
 for(let x=-m;x<m;x++)for(let y=-m;y<m;y++)cells[(x+y+2*m)%2].push([3n*BigInt(x),3n*BigInt(y)]);
 const n=cells[0].length,A=[],B=[];
 for(let color=0;color<2;color++)for(let k=0;k<n;k++){
 let full=new Set(color===0&&mode==='shielded'?large:[]),flip=new Set();
 if(mode!=='aligned'&&color===1)for(let i=0;i<ps.length;i++)if(k===Math.floor(i*n/ps.length))flip.add(ps[i]);
 if(mode==='shielded'&&color===0)for(let i=0;i<large.length;i++)if(k===Math.floor(i*n/large.length))full.delete(large[i]);
 const z=[...full].reduce((a,b)=>a*b,1n),p=nearest(mul(ref,cells[color][k]),ideal(full,flip),z,color,used);
 (color?B:A).push(p);
 }
 return [A,B]
}
const det=(a,b)=>a[0]*b[1]-a[1]*b[0],dot=(a,b)=>a[0]*b[0]+a[1]*b[1];
function arith(f,pin,k,mod,primeList,D2,stats){
 const r=BigInt(f.length),z=gcd(mod,gcd(...pin)),e=mod/gcd(mod,k),L=2n*mod*e/z;if(r<3n)return;
 let al=[1n,1n];for(const p of primeList){if(z%p===0n)continue;if(e%p===0n){al=mul(al,[p,0n]);continue}const v=factor(p),w=mul(pin,conj(v));al=mul(al,w.every(x=>x%p===0n)?v:conj(v))}
 if(N(al)!==L)throw Error('ideal norm');
 const half=v=>v[1]>0n||v[1]===0n&&v[0]>=0n?0:1;
 f=f.slice().sort((a,b)=>{const u=sub(a,pin),v=sub(b,pin);return half(u)-half(v)||-cmp(det(u,v),0n)});
 let best=null,tr=null;for(let i=0;i<f.length;i++){const a=f[i],b=f[(i+1)%f.length],c=f[(i+2)%f.length],v=[dist(a,b),dist(b,c),dist(a,c)].reduce((x,y)=>x>y?x:y);if(best===null||v<best){best=v;tr=[a,b,c]}}
 if(best*r*r>64n*D2)throw Error('short triangle');
 const a=tr[0],divide=b=>{const w=mul(sub(b,a),conj(al));if(w.some(x=>x%L))throw Error('nonintegral');return w.map(x=>x/L)};
 const pts=f.map(divide),u=divide(tr[1]),v=divide(tr[2]),aa=N(u),bb=N(v),cc=N(sub(u,v)),d=det(u,v),w=[aa*v[1]-bb*u[1],u[0]*bb-v[0]*aa];
 if(!d||N(w)!==aa*bb*cc)throw Error('numerator');
 const g=gcd(2n*d,gcd(...w)),M=N(w)/(g*g),seen=new Set();
 for(const x of pts){if(dot(w,x)!==d*N(x))throw Error('circle eq');const y=sub(x.map(t=>2n*d*t),w);if(y.some(t=>t%g))throw Error('g');const v=y.map(t=>t/g);if(N(v)!==M||seen.has(key(v)))throw Error('embedding');seen.add(key(v));stats.embedded++}
 if(M*L**3n>D2**3n||M*L**3n*r**6n>64n**3n*D2**3n)throw Error('radius bound');
 stats.triangles++;if(e>1n)stats.nontrivTriangles++;
 if([aa,bb,cc].every(t=>t<=100000000n)){
 const f=new Map();for(let m of [aa,bb,cc]){for(let p=2n;p*p<=m;p+=p===2n?1n:2n){while(m%p===0n){f.set(p,(f.get(p)||0)+1);m/=p}}if(m>1n)f.set(m,(f.get(m)||0)+1)}
 let h=g*g,cap=4n,exact=4n,prod=1n;for(const [p,t] of f){let a=t;while(h%p===0n){a--;h/=p}if(a<0)throw Error('exponent');prod*=p**BigInt(a);cap*=BigInt(a+1);if(p%4n===1n)exact*=BigInt(a+1);else if(p%4n===3n&&a%2)exact=0n}
 if(h!==1n||prod!==M||r>exact||exact>cap)throw Error('factor bound');stats.factored++;stats.maxRep=Math.max(stats.maxRep,Number(exact))
 }
}
function diameter(A){let m=0n;for(let i=0;i<A.length;i++)for(let j=0;j<i;j++){const d=dist(A[i],A[j]);if(d>m)m=d}return m}
function analyze(A,B,mod,primeList,blocks){
 const n=A.length,all=A.concat(B);if(B.length!==n||new Set(all.map(key)).size!==2*n||all.some(x=>N(x)%mod))throw Error('mask');
 const diam=[diameter(A),diameter(B)],palette=new Set(),matrix=A.map(a=>B.map(b=>dist(a,b)));
 let g=0n,peak=0n;for(const z of all)if(N(z)>peak)peak=N(z);
 for(const row of matrix)for(const k of row){if(!k||blocks.some(bl=>!bl.some(p=>k%BigInt(p)===0n)))throw Error('coverage');palette.add(k);g=gcd(g,k)}
 const stats={triangles:0,nontrivTriangles:0,embedded:0,factored:0,maxRep:0};let ordered=0,minPin=n,maxFiber=0,nontrivRepeat=0;
 for(let s=0;s<2;s++){const C=s?B:A,O=s?A:B;for(let i=0;i<n;i++){let groups=new Map();for(let j=0;j<n;j++){const k=s?matrix[j][i]:matrix[i][j];if(!groups.has(k))groups.set(k,[]);groups.get(k).push(O[j])}minPin=Math.min(minPin,groups.size);for(const [k,f] of groups){const r=f.length;ordered+=r*(r-1);maxFiber=Math.max(maxFiber,r);if(r>1&&mod/gcd(mod,k)>1n)nontrivRepeat++;arith(f,C[i],k,mod,primeList,diam[1-s],stats)}}}
 return {n,K:palette.size,gcd:String(g),diam:diam.map(String),maxNorm:String(peak),ordered,minPin,maxFiber,nontrivRepeat,...stats};
}
let results=[];for(const m of [6,10,16])for(const mode of ['aligned','rare-flips','shielded'])results.push({m,mode,...analyze(...build(m,mode),q,ps,blocks)});
let stress=[];for(const m of [5,65,1105]){const C=[];for(let x=-90;x<=90;x++)for(let y=-90;y<=90;y++){let z=[BigInt(x),BigInt(y)];if(N(z)<=8100n&&N(z)%BigInt(m)===0n)C.push(z)}C.sort((a,b)=>cmp(N(a),N(b))||cmp(a[0],b[0])||cmp(a[1],b[1]));const A=C.filter(x=>N(x)%2n===0n),B=C.filter(x=>N(x)%2n===1n),n=Math.min(A.length,B.length,220);stress.push({q:m,...analyze(A.slice(0,n),B.slice(0,n),BigInt(m),ps.filter(p=>BigInt(m)%p===0n),[])})}
return {blocks,q:String(q),shield:String(shield),results,stress};
}
console.log(JSON.stringify(experiment(),null,2));
