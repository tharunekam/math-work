export function twoFullLines(S,D){
 const V=Array.from({length:25},(_,i)=>i),good=new Set(D),add=(a,b)=>(a%5+b%5)%5+5*(((a/5|0)+(b/5|0))%5),neg=x=>(5-x%5)%5+5*((5-(x/5|0))%5);
 for(const a of D){const two=add(a,a);if(!good.has(two))continue;
  const L=[0,a,two,neg(a),neg(two)],dirs=D.filter(u=>!L.includes(u));
  const full=V.filter(x=>L.every(t=>S.has(add(x,t))));if(full.length<10)continue;
  const occupied=new Set(full);for(const x of full)for(const u of dirs)if(occupied.has(add(x,u)))return true;
 }return false;
}
export function gridRotations(S,D){
 const V=Array.from({length:25},(_,i)=>i),set=new Set(D), add=(a,b)=>(a%5+b%5)%5+5*(((a/5|0)+(b/5|0))%5);
 for(const e of D)for(const f of D){
  if(!set.has(add(e,e))||!set.has(add(f,f))||((e%5)*(f/5|0)-(f%5)*(e/5|0))%5===0)continue;
  const C=Array.from({length:5},()=>Array(5));C[0][0]=0;
  for(let i=1;i<5;i++)C[i][0]=add(C[i-1][0],e);
  for(let i=0;i<5;i++)for(let j=1;j<5;j++)C[i][j]=add(C[i][j-1],f);
  if(!C.some(r=>r.every(x=>S.has(x)))||![0,1,2,3,4].some(j=>C.every(r=>S.has(r[j]))))continue;
  let ok=true;for(let k=1;k<5&&ok;k++){
   let any=false;for(let a=1;a<5&&!any;a++)for(let b=1;b<5&&!any;b++){
    let mask=0;for(let i=0;i<5;i++)for(let j=0;j<5;j++)if(S.has(C[i][j])&&S.has(C[(i+a)%5][(j+b)%5]))
      mask|=1<<((5+k*j-i)%5);
    if(mask===31)any=true;
   }
   ok=any;
  }
  if(ok)return true;
 }return false;
}
