// Node.js exact integer experiments; input JSON files compact64-28.json and compact256-100.json.
// All coordinates in rigidity scopes are small safe integers; CRT arithmetic uses BigInt.
function sq(a,b){return (a[0]-b[0])**2+(a[1]-b[1])**2}
function det(a,b,c){return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])}
function triples(P){if(P.length<3)return null;for(let i=2;i<P.length;i++)if(det(P[0],P[1],P[i]))return [P[0],P[1],P[i]];return null}
function rigid(A,B){
 const all=A.concat(B), keys=new Set(all.map(x=>x.join(','))), ak=new Set(A.map(x=>x.join(',')));
 const seedOrigins=all.filter(([x,y])=>Array.from({length:9},(_,k)=>[x+k%3,y+Math.floor(k/3)]).every(p=>keys.has(p.join(','))&&ak.has(p.join(','))===((x+y+p[0]+p[1])%2===0?ak.has([x,y].join(',')):!ak.has([x,y].join(',')))));
 if(!seedOrigins.length)return {nA:A.length,nB:B.length,seedOrigins:0,certified:0};
 let [x,y]=seedOrigins[0], seed=Array.from({length:9},(_,k)=>[x+k%3,y+Math.floor(k/3)]), known=new Set(seed.map(p=>p.join(','))), cert=[], rounds=[];
 for(;;){let a=A.filter(p=>known.has(p.join(','))),b=B.filter(p=>known.has(p.join(','))), S=new Set(a.flatMap(p=>b.map(q=>sq(p,q)))), added=[];
 for(const p of all.filter(p=>!known.has(p.join(',')))){let opp=ak.has(p.join(','))?b:a;let t=triples(opp.filter(q=>S.has(sq(p,q))));if(t)added.push({p,t});}
 if(!added.length)break;rounds.push({added:added.length,knownBefore:known.size,knownPalette:S.size});for(const e of added){known.add(e.p.join(','));cert.push(e);}
 }
 return {nA:A.length,nB:B.length,seedOrigins:seedOrigins.length,seed,certified:known.size,rounds,cert};
}
function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a}
function mod(a,m){return ((a%m)+m)%m}
function pow(a,e,m){let r=1n;for(;e;e>>=1n,a=a*a%m)if(e&1n)r=r*a%m;return r}
function prime(p){if(p<2)return false;for(let q=2;q*q<=p;q++)if(p%q===0)return false;return true}
function primes(start,count){let a=[];for(let p=start+(1-start%4+4)%4;a.length<count;p+=4)if(prime(p))a.push(p);return a}
function iroot(p){for(let a=2n;a<p;a++){let i=pow(a,(p-1n)/4n,p);if(i*i%p===p-1n)return i}throw Error('sqrt -1')}
function addCRT(x,M,v,p){return [x+M*mod((v-x)*pow(M%p,p-2n,p),p),M*p]}
function actual(m,b,c){let A=[],B=[];for(let j=0;j<m;j++)for(let r=0;r<2;r++)((j+r)%2?B:A).push([BigInt(j),BigInt(j%2)*b+BigInt(r)*c]);let map=new Map;for(const a of A)for(const z of B){let d=(a[0]-z[0])**2n+(a[1]-z[1])**2n;map.set(d,(map.get(d)||0)+1)}return {A,B,map}}
function labels(m,b,c){return Array.from({length:m},(_,k)=>BigInt(k)**2n+(k%2?b*b:c*c))}
function check(m,b,c,blocks=[]){let {A,B,map}=actual(m,b,c),L=labels(m,b,c),S=new Set(L);if(new Set(A.concat(B).map(p=>p.join(','))).size!==2*m||map.size!==S.size||[...S].some(d=>!map.has(d)||d<=0n))throw Error('actual mismatch');let G=[...map.keys()].reduce(gcd,0n);for(let block of blocks){if(block.length!==m)throw Error('assignment');for(let k=0;k<m;k++)if(L[k]%BigInt(block[k]))throw Error('coverage');for(let d of map.keys())if(!block.some(p=>d%BigInt(p)===0n))throw Error('actual block');}return {n:m,b:b.toString(),c:c.toString(),K:map.size,gcd:G.toString(),pairCount:m*m,blocks,palette:[...map].sort((a,b)=>a[0]<b[0]?-1:1).map(([d,v])=>[d.toString(),v])}}
function lift(m,starts){let b=0n,c=0n,Pb=1n,Pc=1n,blocks=[];for(const start of starts){let block=primes(start,m);blocks.push(block);for(let k=0;k<m;k++){let p=BigInt(block[k]),r=k?BigInt(k)*iroot(p)%p:0n;if(k%2)[b,Pb]=addCRT(b,Pb,r,p);else [c,Pc]=addCRT(c,Pc,r,p)}}if(b===0n)throw Error('b');let low=b+BigInt(m)+1n;if(c<low)c+=((low-c+Pc-1n)/Pc)*Pc;if(c%2n===0n)c+=Pc;if(c>b+BigInt(m)+2n*Pc)throw Error('height');let r=check(m,b,c,blocks),H=b+c,P=Pb*Pc;if(r.K!==m||r.gcd!=='1'||H>=2n*Pb+2n*Pc+BigInt(m))throw Error('bound');return {...r,Pb:Pb.toString(),Pc:Pc.toString(),height:H.toString(),period:P.toString(),savingDigits:(P/H).toString().length-1}}
function optimum(m){let counts=new Map;for(let k=1;k<m;k+=2)for(let l=0;l<m;l+=2){let t=k*k-l*l;if(t!==-1)counts.set(t,(counts.get(t)||0)+1)}let [t,max]=[...counts].sort((a,b)=>b[1]-a[1]||Math.abs(a[0])-Math.abs(b[0])||a[0]-b[0])[0];let c=t>0?(t+1)/2:(-t-1)/2,b=t>0?(t-1)/2:(-t+1)/2;let r=check(m,BigInt(b),BigInt(c));if(r.K!==m-max)throw Error('optimum');return {...r,t,maxCollision:max,testedDifferences:counts.size}}
function go(inputs){let rigidScopes=[],liftScopes=[],optimumScopes=[];for(let j of inputs){let r=rigid(j.a,j.b);rigidScopes.push({name:j.name,...r});for(let modulus of [5,7,11,17]){let keep=p=>((p[0]*37+p[1]*19)%modulus+modulus)%modulus!==0;rigidScopes.push({name:j.name+'-delete-mod-'+modulus,...rigid(j.a.filter(keep),j.b.filter(keep))});}}for(let m of [4,6,8,12,16,24,32,48,64])for(let starts of [[101,1009],[101,1009,10007],[1009,10007,100003]])liftScopes.push(lift(m,starts));for(let m of [4,5,6,8,12,16,24,32,48,64,96,128,192,256])optimumScopes.push(optimum(m));return {rigidScopes,liftScopes,optimumScopes};}
if(typeof require!=='undefined'&&typeof module!=='undefined'&&require.main===module){const fs=require('fs');let args=process.argv.slice(2);console.log(JSON.stringify(go(args.map(name=>({...JSON.parse(fs.readFileSync(name,'utf8')),name:name.split('/').pop()}))),null,2));}
