function checkLoss(n,r,start,end) {
 const size=1<<n,all=size-1,pc=new Uint8Array(size),levels=Array.from({length:n+1},()=>[]);for(let s=0;s<size;s++){if(s)pc[s]=pc[s>>1]+(s&1);levels[pc[s]].push(s);}
 const edges=levels[r],req=new Int32Array(size);if(edges.length>25)throw Error('bit representation');for(let s=0;s<size;s++)for(let i=0;i<edges.length;i++)if((s&edges[i])===edges[i])req[s]|=1<<i;
 const ix=b=>31-Math.clz32(b),cl=new Uint8Array(size),N=new Uint8Array(n+1),stat={families:0,ratios:0,badExtensions:0,multiple:0,positiveVariance:0,floorSharp:0,positiveFloor:0};
 for(let F=start;F<Math.min(1<<edges.length,end);F++){stat.families++;N.fill(0);
 for(let s=0;s<size;s++){cl[s]=(req[s]&F)===req[s];N[pc[s]]+=cl[s];}
 for(let k=r;k<n;k++){const L=N[k-1],M=N[k],U=N[k+1];if(!M)continue;let extSum=0,square=0,boundary=0,loss=0;stat.ratios++;
 for(const A of levels[k-1])if(cl[A]){let a=0;for(let y=all^A;y;y&=y-1)a+=cl[A|(y&-y)];extSum+=a;square+=a*a;boundary+=a*(n-k+1-a);}
 for(const B of levels[k])if(cl[B])for(let y=all^B;y;y&=y-1){const x=y&-y,Z=B|x,missing=req[Z]&~F;if(!missing)continue;stat.badExtensions++;let common=B,swaps=0;for(let m=missing;m;m&=m-1)common&=edges[ix(m&-m)];
 for(let s=B;s;s&=s-1){const bit=s&-s;if(cl[Z^bit])swaps|=bit;}if(swaps!==common)throw Error('swap mismatch');
 const gap=r-1-pc[common];if(gap<0||(gap===0)!==((missing&(missing-1))===0))throw Error('multiple obstruction');if(gap)stat.multiple++;loss+=gap;}
 let otherLoss=0;for(const Z of levels[k+1])if(!cl[Z]){let b=0;for(let m=Z;m;m&=m-1)b+=cl[Z^(m&-m)];if(b>r)throw Error('defective faces');otherLoss+=b*(r-b);}if(otherLoss!==loss)throw Error('deletion regrouping');
 const ext=k*M,miss=M*(n-k)-(k+1)*U,variance=L*square-ext*ext;
 if(ext!==extSum||boundary!==(k-r+1)*miss+loss||L*boundary+variance!==(n-k+1)*ext*L-ext*ext)throw Error('boundary identity');
 const arc=miss%r;if(loss<arc*(r-arc))throw Error('obstruction residue');const fract=ext%L,floor=fract*(L-fract);if(variance<floor)throw Error('integral variance');if(variance)stat.positiveVariance++;if(floor)stat.positiveFloor++;if(variance===floor)stat.floorSharp++;
 }}
 return stat;
}
function simplexBounds(n,r){
 const C=(n,k)=>{let a=1n;for(let i=1;i<=k;i++)a=a*BigInt(n+1-i)/BigInt(i);return a;},L=C(n,r-1),rank=BigInt(r),A=BigInt((r-1)*(n-r)+r),relaxed=A*L/(rank*rank);
 let strengthened=relaxed;while(strengthened>0n){const residue=rank*strengthened%L,variance=residue*(L-residue);if(rank*rank*strengthened*strengthened+variance<=A*L*strengthened)break;strengthened--;}
 let joint=strengthened;while(joint>0n){const rem=rank*joint%L,t=BigInt(n-r)*joint%rank;if(rank*rank*joint*joint+rem*(L-rem)+L*t*(rank-t)<=A*L*joint)break;joint--;}return [n,r,String(relaxed),String(strengthened),String(joint)];
}
function twoLevels(n,r,mode){
 const C=(n,k)=>{let a=1;for(let i=1;i<=k;i++)a=a*(n+1-i)/i;return a;},L=C(n,r-1),top=C(n,r),maxU=C(n,r+1),level=(k,l,m,u)=>{if(!l)return m===0&&u===0;const Y=(n-k)*m-(k+1)*u,B=k*m;if(Y<0||B>l*(n-k+1))return false;const z=B%l,t=Y%r;return l*(k-r+1)*Y+(mode>=2?l*t*(r-t):0)+(mode>=1?z*(l-z):0)<=((n-k+1)*l-B)*B;};
 for(let m=top;m>=0;m--){const ceiling=Math.min(maxU,Math.floor((n-r)*m/(r+1)));for(let u=ceiling;u>=0;u--)if(level(r,L,m,u)&&level(r+1,m,u,0))return {edges:m,intermediate:u};}throw Error('empty');
}
const fs=require('node:fs'),path=require('node:path');const read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),'utf8'));
for(const row of read('census.json')){const {n,r,families,...counts}=row;const actual=checkLoss(n,r,0,families);if(actual.families!==families||Object.entries(counts).some(([k,v])=>v!==actual[k]))throw Error('finite census');}
const numerical=read('finite-caps.json');for(const row of numerical.simplex)if(JSON.stringify(row)!==JSON.stringify(simplexBounds(row[0],row[1])))throw Error('one level');for(const [n,r,...v] of numerical.twoLevels)for(let m=0;m<3;m++)if(JSON.stringify(v[m])!==JSON.stringify(twoLevels(n,r,m)))throw Error('two levels');console.log('1116256 labelled families; all individual replacements, boundary moments, integral residues and caps checked');
