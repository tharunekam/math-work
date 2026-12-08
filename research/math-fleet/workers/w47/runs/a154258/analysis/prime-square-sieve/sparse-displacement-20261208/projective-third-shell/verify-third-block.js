const big=BigInt;
function mod(x,n){const r=x%n;return r>=0n?r:r+n}
function gcd(x,y){while(y){const r=x%y;x=y;y=r}return x>=0n?x:-x}
function power(x,e,n){let v=1n;while(e){if(e&1n)v=v*x%n;x=x*x%n;e>>=1n}return v}
function lossless(s){return JSON.parse(s.replace(/("(?:\\.|[^"\\])*")|(-?\d+)/g,(all,str,num)=>str||'"'+num+'"'))}
function terminal(n,tree,seen=new Set()){
 if(n===2n||seen.has(n))return;
 if(n<3n||n>=2n**64n||!tree[String(n)])throw Error("terminal leaf");
 let prod=1n;
 for(const v of tree[String(n)]){
   const [q,e,a]=v.map(big);
   if(!(q>=2n&&q<n&&e>0n&&e<64n&&a>1n&&a<n))throw Error("invalid terminal item");
   terminal(q,tree,seen);prod*=q**e;
   if(power(a,n-1n,n)!==1n||gcd(power(a,(n-1n)/q,n)-1n,n)!==1n)throw Error("Lucas congruence");
 }
 if(prod!==n-1n)throw Error("incomplete factorization");seen.add(n);
}
function link(z){
 const [n,q,a,b,x,y]=['n','q','a','b','x','y'].map(k=>big(z[k]));
 if(!(1n<q&&q<n&&x>=0n&&x<n&&y>=0n&&y<n))throw Error('invalid order or coordinates');
 if(mod(y*y-x*x*x-a*x-b,n)!==0n||gcd(6n*(4n*a*a*a+27n*b*b),n)!==1n)throw Error('singular curve or point');
 const u=q-1n;if(!(u*u>n&&(u*u+n)**2n>4n*(u+2n)**2n*n))throw Error('Hasse threshold');
 let units=1n;
 let counter=0;
 const R=u=>mod(u,n);
 const keep=v=>{units=units*v%n};
 function twice(P){
   if(P===null)return null;
   const [X,Y,Z]=P;
   if(Y===0n)return null;
   keep(Y);counter++;
   const xx=X*X%n, yy=Y*Y%n, yyyy=yy*yy%n, zz=Z*Z%n;
   const S=4n*X*yy%n,M=R(3n*xx+a*(zz*zz%n)),X3=R(M*M-2n*S);
   return [X3,R(M*(S-X3)-8n*yyyy),2n*Y*Z%n];
 }
 function plusBase(P){
   if(P===null)return [x,y,1n];
   const [X,Y,Z]=P;
   const Z2=Z*Z%n, U=x*Z2%n,V=y*(Z2*Z%n)%n,H=R(U-X),r=R(V-Y);
   if(H===0n){
     if(r===0n)return twice(P);
     if(R(V+Y)!==0n)throw Error('ambiguous vertical case');
     return null;
   }
   keep(H);counter++;
   const H2=H*H%n,H3=H2*H%n,XH2=X*H2%n;
   const X3=R(r*r-H3-2n*XH2);
   return [X3,R(r*(XH2-X3)-Y*H3),Z*H%n];
 }
 let point=null;
 for(const bit of q.toString(2)){point=twice(point);if(bit==='1')point=plusBase(point)}
 if(point!==null||gcd(units,n)!==1n)throw Error('order or nonunit projective branch');
 return [q,counter];
}
function check(cert){
 let next=big(cert.prime),ops=0;
 for(const z of cert.links){
   if(big(z.n)!==next)throw Error('chain mismatch');
   const [q,n]=link(z);next=q;ops+=n;
 }
 if(next!==big(cert.leaf))throw Error('incorrect final child');
 const seen=new Set();terminal(next,cert.lucas,seen);
 return {links:cert.links.length,projective_group_operations:ops,terminal_nodes:seen.size};
}
function checkBlock(raw,root){
 const f=[0n,1n],m=big(root.m),sq=m*m,w=big(root.w),k=big(root.k),a=big(root.a);
 if(!(k>0n&&k<(1n<<a)&&m===k*(1n<<a)+1n&&power(w,(m-1n)/2n,m)===m-1n))throw Error('Proth root');
 while(f[f.length-1]<=sq+2n*m)f.push(f[f.length-1]+f[f.length-2]);
 return lossless(raw).map(row=>{
   const i=Number(row.index),t=Number(row.alternative),p=big(row.certificate.prime);
   if(!(i>=2&&t>=2&&i!==t&&f[i]**2n+1n<=2n*m&&f[i]%2n===f[t]%2n&&f[t]**2n-f[i]**2n===big(row.D)&&sq-big(row.D)===p&&p>2n&&p%2n===1n))throw Error('original squared displacement');
   const rec=check(row.certificate);if(rec.links!==Number(row.validated_links))throw Error('length');
   return {index:i,alternative:t,prime:String(p),assigned_inputs:Number(row.assigned_inputs),...rec};
 });
}

function verifyThirdBlock(source, block, palette) {
  const rows = lossless(source);
  const start = 12 * block;
  const expected = Math.min(12, palette.length - start);
  if (rows.length !== expected || expected <= 0) throw Error('certificate count');
  let links = 0, operations = 0, leaves = 0, offsets = 0;
  for (let i = 0; i < expected; i++) {
    const row = rows[i], idx = start + i;
    if (Number(row.index) !== idx || String(row.certificate.prime) !== palette[idx].p)
      throw Error('incorrect palette or index');
    const receipt = check(row.certificate);
    links += receipt.links;
    operations += receipt.projective_group_operations;
    leaves += receipt.terminal_nodes;
    offsets += palette[idx].count;
  }
  return {block, first_index:start, number_of_primes:expected, links, operations, terminal_nodes:leaves, designated_distinct_offsets:offsets};
}
if (typeof require !== 'undefined' && require.main === module) {
  const fs=require('node:fs'), path=require('node:path');
  const [dir,blockName,paletteDir]=process.argv.slice(2);
  const manifest=JSON.parse(fs.readFileSync(path.join(paletteDir,'manifest.json'),'utf8'));
  const palette=manifest.parts.flatMap(p=>JSON.parse(fs.readFileSync(path.join(paletteDir,p),'utf8')));
  const block=Number(blockName.match(/^shell-B64-block-(\d{4})\.json$/)[1]);
  console.log(JSON.stringify(verifyThirdBlock(fs.readFileSync(path.join(dir,blockName),'utf8'),block,palette)));
}
