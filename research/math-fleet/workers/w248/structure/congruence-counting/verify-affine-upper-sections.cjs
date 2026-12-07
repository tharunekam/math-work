'use strict';
const fs=require('node:fs'),zlib=require('node:zlib'),path=require('node:path'),crypto=require('node:crypto');
// Solve all possible signs on at most four independent observed matrices.
function affineCover(X,p){
 const mod=x=>(x%p+p)%p,inv=x=>{let r=1;for(let i=0;i<p-2;i++)r=mod(r*x);return r;};
 const a=[],b=[];
 for(const v of X){
   let y=v.map(mod);
   for(const r of a){const h=y[r.i];for(let j=0;j<4;j++)y[j]=mod(y[j]-h*r.y[j]);}
   const i=y.findIndex(x=>x!==0);if(i<0)continue;
   const h=inv(y[i]);y=y.map(x=>mod(x*h));a.push({i,y});b.push(v.map(mod));if(a.length===4)break;
 }
 function solve(out,rhs){let M=b.map((v,i)=>[...v,rhs[i]]),at=0,c=[];
   for(let j=0;j<4;j++){let k=M.findIndex((v,i)=>i>=at&&v[j]);if(k===-1)continue;
    [M[k],M[at]]=[M[at],M[k]];let h=inv(M[at][j]);M[at]=M[at].map(x=>mod(x*h));
    for(let i=0;i<M.length;i++)if(i!==at){let h=M[i][j];M[i]=M[i].map((x,l)=>mod(x-h*M[at][l]));}c.push(j);at++;
   }
   for(let i=0;i<c.length;i++)out[c[i]]=mod(M[i][4]-M[i].slice(0,4).reduce((r,x,j)=>r+(c.includes(j)?0:x*out[j]),0));
   return {out,c};
 }
 if(a.length<4){let v=solve([0,0,0,0],b.map(()=>0)),j=[0,1,2,3].find(i=>!v.c.includes(i));v.out[j]=1;let h=solve(v.out,b.map(()=>0)).out;if(X.every(x=>mod(x.reduce((r,v,j)=>r+v*h[j],0))===0))return {p,c:h,t:0};throw Error('kernel');}
 for(let mask=0;mask<8;mask++){const v=solve([0,0,0,0],[1,...[0,1,2].map(i=>(mask>>i)&1?1:-1)]).out;
   if(X.every(x=>[1,p-1].includes(mod(x.reduce((r,y,j)=>r+y*v[j],0)))))return {p,c:v,t:1};}
 return null;
}
function divisors(n){let v=[];for(let i=2;i<=n;i++)if(n%i===0){v.push(i);while(n%i===0)n/=i;}return v;}

function readPacket(file){
 const packet=JSON.parse(fs.readFileSync(file,'utf8')),bytes=zlib.gunzipSync(Buffer.from(packet.gzip_base64,'base64'));
 if(crypto.createHash('sha256').update(bytes).digest('hex')!==packet.sha256)throw Error('packet checksum');
 return bytes.toString('utf8');
}
function fit(n,X){return divisors(n).filter(p=>p>=7).map(p=>affineCover(X,p)).find(Boolean)||null;}
function check(){
 const dir=path.resolve(__dirname,'../../enumeration/row-fiber'),rows=[];
 for(const file of fs.readdirSync(dir)){
   if(!/^signed-row-fibers-\d+-\d+\.json$/.test(file))continue;
   for(const line of readPacket(path.join(dir,file)).trim().split('\n')){
     const r=JSON.parse(line);if(r.n<1025||r.n>1260)continue;
     rows.push([r.n,r.terminal.length,fit(r.n,r.terminal)]);
   }
 }
 rows.sort((a,b)=>a[0]-b[0]);
 if(rows.length!==236||!rows.every((x,i)=>x[0]===1025+i))throw Error('coverage');
 const tails=[];
 for(const n of [1035,1105]){
   const q=JSON.parse(readPacket(path.join(dir,'upper-'+n+'.json')));
   for(let j=q.j;j<q.rank.length;j++){
     const X=q.selected.filter(x=>x[0]>=j).map(x=>x.slice(1));
     if(X.length!==q.rank.slice(j).reduce((a,b)=>a+b,0))throw Error('upper cardinality');
     tails.push([n,j,X.length,fit(n,X)]);
   }
 }
 return {rows,tails};
}
if(require.main===module)console.log(JSON.stringify(check()));
module.exports={affineCover,check};
