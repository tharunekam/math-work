'use strict'
const L=10080,s=Array(L).fill(0);s[0]=1
for(let k=1;k<=9;k++)for(let n=k;n<L;n++)s[n]^=s[n-k]
const B=1n<<42n,ceil=(a,b)=>(a+b-1n)/b,ab=x=>x<0n?-x:x
function sqr(a){if(a<2n)return a;let r=1n<<BigInt(Math.ceil(a.toString(2).length/2));for(;;){const q=(r+a/r)>>1n;if(q>=r)return r;r=q}}
function sqrtUp(a){let r=sqr(a);return r*r===a?r:r+1n}
const dirs=[[1,0],[0,1],[1,1],[1,-1],[2,1],[2,-1],[1,2],[1,-2],[3,1],[3,-1],[1,3],[1,-3]].map(([a,b])=>[BigInt(a),BigInt(b),sqrtUp(BigInt((a*a+b*b))*B*B)])
const MM=74
function test(k,x,y,w,receipt){
 const d=sqrtUp(2n*w*w),r=sqrtUp(x*x+y*y),R=r+d;if(R>=B)return false
 const xx=[B],yy=[0n],pp=[B]
 for(let j=1;j<=MM+1;j++){xx[j]=(xx[j-1]*x-yy[j-1]*y)/B;yy[j]=(xx[j-1]*y+yy[j-1]*x)/B;pp[j]=ceil(pp[j-1]*R,B)}
 for(const res of [2,6,3,5,8,4,0,1,7].filter(i=>i<k)){
  let first=0;while(!s[(k*first+res)%L])first++
  const acts=[];let gap=ceil(pp[MM+1]*B,B-R)
  for(let j=1;j<=MM;j++)if(s[(k*(first+j)+res)%L]){acts.push(j);gap+=2n*BigInt(j)+ceil(BigInt(j)*d*pp[j-1],B)}
  const tails=Array.from({length:acts.length+1},()=>[])
  for(let j=0;j<dirs.length;j++){
   const [a,b,norm]=dirs[j];tails[acts.length][j]=ceil(norm*gap,B)
   for(let m=acts.length-1;m>=0;m--){const p=acts[m];tails[m][j]=tails[m+1][j]+ab(a*xx[p]+b*yy[p])}
  }
  let count=0
  function possible(i,u,v){
   if(++count>6000)return true
   for(let j=0;j<dirs.length;j++)if(ab(dirs[j][0]*u+dirs[j][1]*v)>tails[i][j])return false
   if(i===acts.length)return true
   const p=acts[i],sg=u*xx[p]+v*yy[p]>0n?-1n:1n
   return possible(i+1,u+sg*xx[p],v+sg*yy[p])||possible(i+1,u-sg*xx[p],v-sg*yy[p])
  }
  if(!possible(0,B,0n)){receipt.squares++;receipt.sign_nodes+=count;return true}
 }
 return false
}
const requests=[[2,655027,693000],[4,738752,751200],[8,779381,786400],[9,760248,764400]]
const result=[]
for(const [k,lo,hi] of requests){
 let rec={row:k,triangle_inner_millionths:lo,certified_disk_millionths:hi,squares:0,sign_nodes:0,maximum_depth:0}
 const den=1000000n,inner=BigInt(lo)*B,outer=BigInt(hi)*B
 function walk(l,x,y,w){
  if((x*x+y*y)*den*den>outer*outer||((x+w)*(x+w)+(y+w)*(y+w))*den*den<inner*inner)return
  const h=w/2n
  if(l>=3&&test(k,x+h,y+h,h,rec)){rec.maximum_depth=Math.max(rec.maximum_depth,l);return}
  if(l>=17)throw Error('unclosed square '+[l,x,y,w])
  walk(l+1,x,y,h);walk(l+1,x+h,y,h);walk(l+1,x,y+h,h);walk(l+1,x+h,y+h,h)
 }
 walk(0,0n,0n,B);result.push(rec)
}
console.log(JSON.stringify(result,null,2))
