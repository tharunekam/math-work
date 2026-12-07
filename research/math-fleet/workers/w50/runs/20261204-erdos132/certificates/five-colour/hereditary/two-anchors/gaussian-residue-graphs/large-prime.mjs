export function largePrimeProfiles(){
 const S=3,T=[[0,0],[1,0],[0,1],[-1,0]],std=(a,b)=>a===0||b===0||Math.abs(a)===Math.abs(b);
 const reps=new Map([["generic",null]]),gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
 for(let i=-S;i<=S;i++)for(let j=-S;j<=S;j++)for(const [x,y]of T){
  let a=i-x,b=j-y;if(std(a,b))continue;const v=gcd(Math.abs(a),Math.abs(b));a/=v;b/=v;if(a<0){a=-a;b=-b;}reps.set(a+","+b,[a,b]);
 }
 const res=[];
 for(const U of reps.values()){
  const good=(a,b)=>std(a,b)||(U!==null&&std(U[0]*a+U[1]*b,U[1]*a-U[0]*b));
  const arc=(a,b)=>Math.abs(a)<=S&&Math.abs(b)<=S&&T.every(([x,y])=>good(a-x,b-y));
  const points=[[0,0]],seen=new Set(["0,0"]);let E=0;
  for(let i=0;i<points.length;i++){let [x,y]=points[i];for(const [a,b]of [[x+1,y],[x-1,y],[x,y+1],[x,y-1]])if(arc(a,b)){E++;let id=a+","+b;if(!seen.has(id)){seen.add(id);points.push([a,b]);}}}
  if(points.some(([x,y])=>Math.max(Math.abs(x),Math.abs(y))>=S))throw Error("component escapes the local box");
  if(E/2>points.length)throw Error("component has excess cycles");
  res.push({U,points,edges:E/2,vertices:points.length});
 }
 return res;
}