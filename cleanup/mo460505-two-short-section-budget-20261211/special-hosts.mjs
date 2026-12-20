// Exact finite projective plane and necessary arithmetic regression.
// Node.js; no dependencies.
console.log(JSON.stringify((function audit(){
 const norm=v=>{let a=v.find(x=>x!==0);return a===undefined?null:v.map(x=>x*a%3).join("")};
 const pts=[];for(let i=0;i<27;i++){let v=[i%3,Math.floor(i/3)%3,Math.floor(i/9)];if(norm(v)===v.join(""))pts.push(v)}
 const idx=new Map(pts.map((v,i)=>[v.join(""),i]));
 const lines=new Map();
 for(let i=0;i<pts.length;i++)for(let j=i+1;j<pts.length;j++){
   let a=pts[i],b=pts[j],l=[i,j,idx.get(norm(a.map((x,k)=>(x+b[k])%3))),idx.get(norm(a.map((x,k)=>(x+2*b[k])%3)))].sort((x,y)=>x-y);
   if(new Set(l).size!==4)throw Error("line");lines.set(l.join(","),l)
 }
 let caps=0,centers=0,profiles={};const L=[...lines.values()];
 if(pts.length!==13||L.length!==13)throw Error("plane");
 for(let a=0;a<13;a++)for(let b=a+1;b<13;b++)for(let c=b+1;c<13;c++)for(let d=c+1;d<13;d++){
  const S=new Set([a,b,c,d]);if(L.some(l=>l.filter(x=>S.has(x)).length>2))continue;caps++;
  for(let p=0;p<13;p++)if(!S.has(p)){
    const counts=L.filter(l=>l.includes(p)).map(l=>l.filter(x=>S.has(x)).length).sort((x,y)=>x-y).join(",");
    if(!["0,1,1,2","0,0,2,2"].includes(counts))throw Error("projection");centers++;profiles[counts]=(profiles[counts]||0)+1;
  }
 }
 const feasible=[];let checked=0;
 for(let q=85;q<=87;q++)for(let d1=1;d1<=2;d1++)for(let d2=1;d2<=2;d2++)for(let D=0;D<=d1+d2;D++)for(let U=0;U<=6;U++){
   checked++;
   if(D<d1+d2-(q-85)||2*D>87-q||U<d1+d2||3*U>103-q)continue;
   if(q!==87||d1!==1||d2!==1||D!==0||U<2||U>5)throw Error("boundary");
   feasible.push({q,d1,d2,D,U})
 }
 if(feasible.length!==4)throw Error("row count");
 return {points:pts.length,lines:L.length,caps,centers,profiles,checked,feasible}
})(),null,2));
