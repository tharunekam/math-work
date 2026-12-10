const fs=require('node:fs');
function replay(data,certs){
 const check=(v,s)=>{if(!v)throw Error(s)},N=([x,y])=>x*x+y*y,gcd=(x,y)=>y?gcd(y,x%y):x<0n?-x:x;
 function pow(x,n,m){let y=1n;for(;n;n>>=1n,x=x*x%m)if(n&1n)y=y*x%m;return y}
 function product(ts,h){let x=1n,y=0n;for(let j=0;j<ts.length;j++){let z=BigInt(ts[j])*((h>>j&1)?-1n:1n);[x,y]=[x-y*z,y+x*z]}return [x,y]}
 function stats(A,types,ps,L,t,common){
  const n=A.length,keys=new Set(A.map(v=>v.toString()));check(keys.size===n&&A.every(([x,y])=>!keys.has([-x,-y].toString())),"disjoint");
  const pal=new Set(),cat=[new Set(),new Set(),new Set()],norms=A.map(N),perPrime=ps.map(()=>0);let G=0n,edges=0,maxFiber=0,deficit=0,pin0=0,X=0n,unitPairs=0,primeChecks=0;
  for(let i=0;i<n;i++){let row=new Map();if(norms[i]>X)X=norms[i];for(let j=0;j<n;j++){const d=norms[i]+norms[j]+2n*(A[i][0]*A[j][0]+A[i][1]*A[j][1]);check(d>0n,"positive");pal.add(d);cat[Number(types[i].k!==0)+Number(types[j].k!==0)].add(d);G=gcd(G,d);row.set(d,(row.get(d)||0)+1);if(d===L)edges++;
   let unit=true;for(let z=0;z<ps.length;z++){const zero=d%ps[z]===0n;if(zero){perPrime[z]++;unit=false}if(common){const slot=Math.floor(z/2),bit=1<<slot,u=types[i],v=types[j];const loc=a=>a.k===0?(a.h&bit?0:1):a.k&bit?(a.h&bit?-1:1):0;check(zero===(loc(u)*loc(v)!==-1),"local type divisibility")}primeChecks++}if(unit)unitPairs++;
  }if(i===0)pin0=row.size;deficit+=n-row.size;for(const m of row.values())maxFiber=Math.max(maxFiber,m)}
  return {n,K:pal.size,cats:cat.map(v=>v.size),G,X,edges,maxFiber,deficit,pin0,primeChecks,unitPairs,perPrime};
 }
 const output=[];
 for(const c of data){const {b,common}=c,t=2**b,ps=c.ps.map(BigInt),Q=BigInt(c.Q),A=[],types=[];for(let h=0;h<t;h++){const [x,y]=product(c.T,h),[u,v]=product(c.S,0);A.push([x*u-y*v,x*v+y*u]);types.push({h,k:0});for(let k=1;k<t;k++){const [r,s]=product(c.S,k),a=r-u,z=s-v;A.push([x*a-y*z,x*z+y*a]);types.push({h,k})}}
  const L=BigInt(c.L),base=stats(A,types,ps,L,t,common);for(const k of ["n","K","G","X","edges","maxFiber","deficit","pin0","primeChecks","unitPairs"])check(String(base[k])===String(c.stats[k]),"base "+k);check(JSON.stringify(base.cats)===JSON.stringify(c.stats.cats),"cats");check(JSON.stringify(base.perPrime)===JSON.stringify(c.stats.perPrime),"perPrime");
  if(common){check(base.unitPairs===t+2,"unit pair count");check(base.perPrime.every(z=>z===t**4-(t**3/4+t**4/8)),"local count")}
  let lift=null,cert=null,tau=null;
  if(common){cert=certs[Math.min(b,3)-1];const s=BigInt(cert.p),[x,y]=cert.delta.map(BigInt),k=BigInt(cert.k),e=BigInt(cert.e);check(s===k*(1n<<e)+1n&&k%2n===1n&&k<(1n<<e)&&pow(BigInt(cert.a),(s-1n)/2n,s)===s-1n&&x*x+y*y===s,"Proth");check(!ps.includes(s),"new prime");const C=A.map(([u,v])=>[x*u-y*v,x*v+y*u]);tau=1n;while(C.some(([u,v])=>N([u+Q*tau,v])%s===0n))tau++;const D=C.concat(C.map(([u,v])=>[u+Q*tau,v]));lift=stats(D,types.concat(types),ps,s*L,t,true);check(lift.G===1n&&lift.X<(Q*s)**2n&&lift.unitPairs===4*(t+2),"lift");check(lift.edges>=2*t*(t-1),"lift designated");
  }output.push({b,common,base,lift,cert,tau})
 }
 return output;
}
const certs=[{"p":"193428131138340667952988161","k":"5","e":85,"a":"3","delta":["13498352697569","3350015759720"]},{"p":"6778405929978135047846787826507906170115477706176711721180480810919200007794208135902819052360361807519245826428462170113","k":"21","e":397,"a":"5","delta":["1984064597493536970424745641359980913333759055602345652294812","1685791684328447557413203945979477227142198999546948657314137"]},{"p":"5775332850413068486315403722600942446634993515914089375723351127796855697512074259765104942652701153656003350925787937535079076216299954250203171659685989586688805899004807979607438926356724770479101036968140156222701324371401601355222370530150274205891644373750471482282462849891373286974921149309814937017599692929761281","k":"935","e":1059,"a":"3","delta":["63808591937351398578978176276698923043488481911704770271426893239882659575110666284875239535850541306296817025956586182980856838627162076397616021372740099679516","41277069244141384138427374284688259956203760258553146747092791986982430401715908409299902148015349115298365898850740166791883398237749320357240832172264138447705"]}];
console.log(JSON.stringify(replay(JSON.parse(fs.readFileSync(process.argv[2]||'coupled-chords.json','utf8')),certs),(_,v)=>typeof v==='bigint'?v.toString():v,2));
