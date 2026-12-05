function graphModel(n){let es=[];for(let j=1;j<n;j++)for(let i=0;i<j;i++)es.push(1<<j|1<<i);let N=1<<es.length,pop=n=>n.toString(2).replace(/0/g,'').length,e=Array.from({length:N},(_,i)=>pop(i)),tau=e.map((_,m)=>{let best=n;for(let t=0;t<1<<n;t++)if(pop(t)<best&&es.every((v,k)=>!(m>>k&1)||(v&t)))best=pop(t);return best});let ok=e.map((ei,i)=>e.map((ej,j)=>i!==j&&ei*ej>0&&tau[i]*ej*ej+tau[j]*ei*ei>2*tau[i&j]*ei*ej));return {n,N,e,tau,ok};}

function maximal(c){const M=graphModel(4), {e,tau}=M,N=63,bit=Array.from({length:N},(_,i)=>1n<<BigInt(i)),adj=Array.from({length:N},(_,i)=>{let r=0n;for(let j=0;j<N;j++){if(i===j)continue;let a=i+1,b=j+1,p=c*tau[a]-e[a]**2,q=c*tau[b]-e[b]**2,z=c*tau[a&b]-e[a]*e[b];if(z>0&&z*z>=p*q)continue;r|=bit[j]}return r});let cl=[],sz={},nn=0;function bits(x){let n=0;while(x){n++;x&=x-1n}return n};function ind(x){let l=Number(x&0xffffffffn);if(l)return 31-Math.clz32(l);else return 63-Math.clz32(Number(x>>32n))};function BK(r,p,x){if(!(p|x)){cl.push(r.toString(16));sz[bits(r)]=(sz[bits(r)]||0)+1;return}let t=p|x,k=-1,m=0;while(t){let b=t&(-t);t^=b;let i=ind(b),n=bits(p&adj[i]);if(n>m||k<0){k=i;m=n}}let avail=p&~adj[k];while(avail){let b=avail&(-avail),i=ind(b);avail^=b;BK(r|b,p&adj[i],x&adj[i]);p^=b;x|=b}nn++}BK(0n,(1n<<63n)-1n,0n);return {cl,sz,nn}}

function maps4(){let E=[[0,1],[0,2],[1,2],[0,3],[1,3],[2,3]],ps=[];function rec(k,p){if(k==4){ps.push(p);return}for(let j=0;j<4;j++)if(!p.includes(j))rec(k+1,p.concat(j))}rec(0,[]);return ps.map(p=>Array.from({length:64},(_,s)=>E.reduce((r,[a,b],i)=>{let x=p[a],y=p[b];if(x>y)[x,y]=[y,x];return r+(((s>>i)&1)<<(y*(y-1)/2+x))},0)))}

function orbits(maximalSupports, permutations) {
  const seen = new Set(), representatives = [];
  for (const raw of maximalSupports) {
    if (seen.has(raw)) continue;
    const mask = BigInt('0x' + raw);
    const support = Array.from({length:63}, (_, i)=>i+1).filter(g=>mask & (1n << BigInt(g-1)));
    representatives.push(support);
    for (const p of permutations) {
      let b = 0n;
      for (const g of support) b |= 1n << BigInt(p[g]-1);
      seen.add(b.toString(16));
    }
  }
  return representatives;
}


function witness(S,M){const n=S.length,m=n+1,last=n+m, T=Array.from({length:m+1},()=>Array(last+1).fill(0n)),b=[];for(let i=0;i<n;i++)for(let j=0;j<n;j++)T[i][j]=BigInt(-M[S[i]][S[j]]);for(let j=0;j<n;j++){T[n][j]=1n;T[m][j]=-1n}T[n][last]=1n;for(let i=0;i<m;i++){T[i][n+i]=1n;b[i]=n+i}let D=1n,t=0;for(;;){let c=-1;for(let j=0;j<last;j++)if(T[m][j]<0n){c=j;break}if(c<0)break;if(++t>10000)throw Error('simplex cycle');let r=-1;for(let i=0;i<m;i++)if(T[i][c]>0n){if(r<0||T[i][last]*T[r][c]<T[r][last]*T[i][c]||(T[i][last]*T[r][c]===T[r][last]*T[i][c]&&b[i]<b[r]))r=i}if(r<0)throw Error('unbounded');let a=T[r][c];for(let i=0;i<=m;i++)if(i!==r){let z=T[i][c];for(let j=0;j<=last;j++)if(j!==c){T[i][j]=(a*T[i][j]-z*T[r][j])/D}T[i][c]=0n}D=a;b[r]=c}
let y=[];for(let i=0;i<m;i++)if(b[i]<n&&T[i][last]>0n)y.push([S[b[i]],T[i][last]]);if(y.length){for(let v of S){if(y.reduce((s,[u,f])=>s+BigInt(M[v][u])*f,0n)<0n)throw Error('bad tableau')};let gcd=(a,b)=>b?gcd(b,a%b):a,g=y.reduce((g,[u,a])=>gcd(g,a),0n);return y.map(([v,a])=>[v,(a/g).toString()])}return null}

function certify(oo){const mods=graphModel(4),{e,tau}=mods,M=e.map((_,i)=>e.map((_,j)=>14*tau[i&j]-e[i]*e[j])),done=new Map,bad=[],stop=new Set;const go=(S)=>{if(!S.length)return true;let key=S.join(',');if(done.has(key))return true;if(stop.has(key))return false;let m=S.length,cb=null;outer:for(let L=1;L<=3;L++){if(L===1){for(let u of S)if(S.every(v=>M[v][u]>=0)){cb=[[u,1]];break outer}}else if(L===2){for(let i=0;i<m;i++)for(let j=0;j<i;j++){let a=S[i],b=S[j],lo=0,hi=Infinity,loRat=[0,1],ok=true;for(let v of S){let x=M[v][a],y=M[v][b];if(x===0){if(y<0){ok=false;break}}else if(x>0){if((-y)/x>lo){lo=(-y)/x;loRat=[-y,x]}}else{hi=Math.min(hi,y/(-x))}if(lo>hi){ok=false;break}}if(ok&&hi>0&&lo<=hi){let [a1,b1]=loRat;if(a1===0){b1=100;a1=1}if(S.every(v=>M[v][a]*a1+M[v][b]*b1>=0)){cb=[[a,a1],[b,b1]];break outer}}}}else{for(let i=0;i<m;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++)for(let v1=1;v1<=3;v1++)for(let v2=1;v2<=3;v2++)for(let v3=1;v3<=3;v3++){let a=S[i],b=S[j],c=S[k];if(S.every(v=>M[v][a]*v1+M[v][b]*v2+M[v][c]*v3>=0)){cb=[[a,v1],[b,v2],[c,v3]];break outer}}}}if(!cb)cb=witness(S,M);if(!cb){bad.push(S);stop.add(key);return false}let okay=true;for(let [a] of cb){if(!go(S.filter(v=>v!==a)))okay=false}if(okay)done.set(key,cb);else stop.add(key);return okay};let pass=0;for(let s of oo)if(go(s))pass++;return {bad,pass,done:[...done],stops:stop.size}}

function proveCoverage(sets){let {e,tau}=graphModel(4),N=63,mat=e.map((_,i)=>e.map((_,j)=>14*tau[i&j]-e[i]*e[j])),nmask=(1n<<63n)-1n,bit=Array.from({length:N},(_,i)=>1n<<BigInt(i));const comp=Array.from({length:N},(_,i)=>bit.reduce((z,b,j)=>z|((i===j||mat[i+1][j+1]<=0||mat[i+1][j+1]**2<mat[i+1][i+1]*mat[j+1][j+1])?b:0n),0n)),map=new Map(sets.map((s,i)=>[s,i])),nodes=new Map;let leaves=0;function count(s){let n=0;while(s){n++;s&=s-1n}return n}function go(s){if(nodes.has(s))return;let p=-1,nb=0;for(let i=0;i<N;i++)if(s&bit[i]){let k=count(s&~comp[i]);if(k>nb){nb=k;p=i}}if(p<0){let z=s;for(let i=0;i<N;i++)if(!(z&bit[i])&&!(z&~comp[i]))z|=bit[i];let k=map.get(z.toString(16));if(k===undefined)throw Error('uncovered');nodes.set(s,-1-k);leaves++;return}go(s&~bit[p]);go(s&comp[p]);nodes.set(s,p)}go(nmask);return {nodes:[...nodes].map(([mask,rule])=>[mask.toString(16),rule]),leaves}}
function generate() {
  const maximalSupports = maximal(14).cl;
  const representatives = orbits(maximalSupports,maps4());
  const positive = certify(representatives);
  if (positive.pass !== representatives.length || positive.bad.length || positive.stops)
    throw Error("unresolved positive cones");
  const coverage = proveCoverage(maximalSupports);
  return {schema:"four-vertex-cover-certificate-v1", constant:14,
    edgeOrder:[[0,1],[0,2],[1,2],[0,3],[1,3],[2,3]],
    maximalSupports, representatives, coverage:coverage.nodes, positive:positive.done};
}

if(require.main===module) {
  const fs=require('node:fs'), zlib=require('node:zlib');
  const path=process.argv[2]||'certificate.json.gz';
  const data=Buffer.from(JSON.stringify(generate())+'\n','utf8');
  fs.writeFileSync(path,path.endsWith('.gz')?zlib.gzipSync(data,{level:9}):data);
}
