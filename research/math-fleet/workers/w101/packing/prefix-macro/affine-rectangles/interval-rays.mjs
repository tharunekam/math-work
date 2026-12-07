import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";

// A tile row is [short side, x, y, width, height]. A ray row appends
// the common derivative of both dimensions, then the two origin derivatives.

export function deformation(board,joinEndpoints=false){
 const {w,h,tiles}=board;
 const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b]}return a};
 const norm=row=>{let g=0n;for(let a of row)g=gcd(g,a);if(g>1n)for(let i=0;i<row.length;i++)row[i]/=g;return row};
 let faces=[],tf=[];
 for(const [k,x,y,W,H] of tiles){const n=faces.length;faces.push([0,x,y,y+H],[0,x+W,y,y+H],[1,y,x,x+W],[1,y+H,x,x+W]);tf.push([n,n+1,n+2,n+3])}
 const pp=faces.map((_,i)=>i),find=i=>pp[i]===i?i:pp[i]=find(pp[i]),union=(i,j)=>{pp[find(i)]=find(j)};
 for(let i=0;i<faces.length;i++)for(let j=0;j<i;j++){let [li,v,a,b]=faces[i],[lj,u,c,d]=faces[j];let q=Math.min(b,d)-Math.max(a,c);if(li===lj&&v===u&&(q>0||joinEndpoints&&q===0||v===0||li===0&&v===w||li===1&&v===h))union(i,j)}
 let map=new Map();const ix=faces.map((_,i)=>{let v=find(i);if(!map.has(v))map.set(v,map.size);return map.get(v)}),cols=map.size,mat=[];
 const eq=(pairs,rhs)=>{let z=Array(cols+1).fill(0n);for(let [i,c]of pairs)z[ix[i]]+=BigInt(c);z[cols]=BigInt(rhs);mat.push(z)};
 for(let [l,r,b,t] of tf)eq([[r,1],[l,-1],[t,-1],[b,1]],0);
 for(let [dir,val,rhs]of [[0,0,0],[1,0,0],[1,h,1]])eq([[faces.findIndex(f=>f[0]===dir&&f[1]===val),1]],rhs);
 let row=0,piv=[];
 for(let col=0;col<cols&&row<mat.length;col++){let p=mat.findIndex((z,i)=>i>=row&&z[col]!==0n);if(p<0)continue;[mat[p],mat[row]]=[mat[row],mat[p]];
  for(let i=0;i<mat.length;i++)if(i!==row&&mat[i][col]!==0n){let a=mat[row][col],b=mat[i][col],g=gcd(a,b);mat[i]=norm(mat[i].map((v,k)=>(a/g)*v-(b/g)*mat[row][k]));}
  piv.push(col);row++;
 }
 if(mat.some(z=>z.slice(0,cols).every(v=>v===0n)&&z[cols]!==0n))return null;
 if(piv.length<cols)return {nullity:cols-piv.length};
 let den=1n;for(let i=0;i<row;i++){let b=mat[i][piv[i]],a=mat[i][cols];b/=gcd(a,b);if(b<0n)b=-b;den=den/gcd(den,b)*b}
 let v=Array(cols).fill(0);for(let i=0;i<row;i++){let q=mat[i][cols]*den/mat[i][piv[i]];if(q>9007199254740991n||q< -9007199254740991n)throw Error("overflow");v[piv[i]]=Number(q)}
 let At=v[ix[faces.findIndex(f=>f[0]===0&&f[1]===w)]],Bt=Number(den),out=[];
 for(let i=0;i<tiles.length;i++){const [l,r,b,t]=tf[i].map(j=>v[ix[j]]),[k,x,y,W,H]=tiles[i];if(r-l!==t-b)throw Error("not square derivative");out.push([k,x,y,W,H,r-l,l,b])}
 return {width:[w,At],height:[h,Bt],tiles:out};
}

export function verifyBoard(w,h,rows){
  if(![w,h].every(x=>Number.isSafeInteger(x)&&x>0))return false;
  const labels=new Set();
  let area=0;
  for(let i=0;i<rows.length;i++){
    const [k,x,y,a,b]=rows[i];if(!rows[i].every(Number.isSafeInteger)||k<1||Math.min(a,b)!==k||Math.abs(a-b)!==1||x<0||y<0||x+a>w||y+b>h||labels.has(k))return false;
    for(let j=0;j<i;j++){const [,u,v,c,d]=rows[j];if(x+a>u&&u+c>x&&y+b>v&&v+d>y)return false;}
    labels.add(k);area+=a*b;
  }
  return area===w*h;
}
export function atTime(z,t){
  const [w,A]=z.width,[h,B]=z.height;
  return { w:w+t*A,h:h+t*B,tiles:z.tiles.map(([k,x,y,a,b,p,u,v])=>[k+p*t,x+u*t,y+v*t,a+p*t,b+p*t])};
}
export function checkFamily(z){
 const [w,A]=z.width,[h,B]=z.height;const exceptions=new Set();
 if(!verifyBoard(w,h,z.tiles.map(q=>q.slice(0,5))))throw Error("source board is invalid");
 let area=[0n,0n,0n],fits=A>=0&&B>=0;
 for(let i=0;i<z.tiles.length;i++){
  const [k,x,y,a,b,p,u,v]=z.tiles[i];
  fits= fits && p>=0 && u>=0 && v>=0 && u+p<=A && v+p<=B;
  area[0]+=BigInt(a)*BigInt(b);area[1]+=BigInt(a+b)*BigInt(p);area[2]+=BigInt(p)**2n;
  for(let j=0;j<i;j++){
   const [l,r,s,c,d,q,U,V]=z.tiles[j];let ok=false;
   for(const [g,f] of [[r-x-a,U-u-p],[x-r-c,u-U-q],[s-y-b,V-v-p],[y-s-d,v-V-q]])if(g>=0&&f>=0)ok=true;
   fits=fits&&ok;if(q!==p&&(k-l)%(q-p)===0&&(k-l)/(q-p)>=0)exceptions.add((k-l)/(q-p));
  }
 }
 const target=[BigInt(w)*BigInt(h),BigInt(w)*BigInt(B)+BigInt(h)*BigInt(A),BigInt(A)*BigInt(B)];if(area.some((x,i)=>x!==target[i]))fits=false;
 return {allNonnegative:fits,integerLabelCollisions:[...exceptions].sort((a,b)=>a-b)};
}
if(process.argv[1]===fileURLToPath(import.meta.url)){
  const certificate=JSON.parse(readFileSync(new URL("./interval-rays.json",import.meta.url),"utf8"));
  for(const {z,check,joinEndpoints} of certificate.families){
    const seed=atTime(z,0);
    const reconstructed=deformation(seed,joinEndpoints);
    if(JSON.stringify(reconstructed)!==JSON.stringify(z))throw Error("affine ray mismatch");
    if(JSON.stringify(checkFamily(z))!==JSON.stringify(check))throw Error("symbolic check mismatch");
  }
  for(const board of certificate.squares){
    if(!verifyBoard(board.w,board.h,board.tiles)||board.w!==board.h)throw Error("square verification failed");
  }
  console.log(JSON.stringify({families:certificate.families.length,squares:certificate.squares.length}));
}
