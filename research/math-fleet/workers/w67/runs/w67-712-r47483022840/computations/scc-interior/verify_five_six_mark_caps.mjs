function gcd(a,b){while(b){const t=a%b;a=b;b=t;}return a;}
function rat(a,b=1){const g=gcd(Math.abs(a),b);return [a/g,b/g];}
const add=(x,y)=>rat(x[0]*y[1]+y[0]*x[1],x[1]*y[1]),mul=(x,y)=>rat(x[0]*y[0],x[1]*y[1]),neg=x=>[-x[0],x[1]],max=(x,y)=>x[0]*y[1]>=y[0]*x[1]?x:y;
const bits=i=>i.toString(2).replaceAll("0","").length,hyp=[];
for(let k of [5,6]){let sets=0,owners=0,marked=0;
 for(let mask=0;mask<128;mask++){if(bits(mask)!==k)continue;sets++;let rows=Array.from({length:7},(_,i)=>i+1).filter(x=>mask&(1<<(x-1)));
  for(let x of rows){owners++;let dist=rows.filter(y=>y!==x).map(y=>bits(x^y));if(dist.filter(d=>d===3).length>1||(k===6&&!dist.includes(1)))throw Error("cube counts");
   for(let j of [1,2,4])if(!(x&j)&&rows.every(y=>x===y||!!(y&j))){marked++;if(k!==5||!rows.includes(x|j))throw Error("marked singleton geometry");}}
 }hyp.push({k,sets,owners,markedSingletonOwners:marked});}
let corners=[];for(const kind of ["5 unmarked","5 marked","6 unmarked"]){let vals=[];for(const h of [rat(1,2),rat(1)])for(const z of [rat(0),rat(1,3)]){
 const x=mul(mul(rat(3,4),z),[h[1],h[0]]),d2=max(rat(3,8),x),k=Number(kind[0]);
 let rest=kind==="5 marked"?add(rat(3,2),max(mul(rat(3,8),h),x)):
 kind==="5 unmarked"?add(rat(1,2),mul(rat(3),d2)):
 add(add(rat(1,2),max(rat(3,16),x)),mul(rat(3),d2));
 const v=add(mul(rat(1,2),add(rat(k),add(h,rest))),mul(rat(-1,4),z));vals.push({h,z,upper:v});}
 const cap=vals.map(x=>x.upper).reduce(max);
 const expected=kind==="5 unmarked"?rat(61,16):kind==="5 marked"?rat(63,16):rat(53,12);
 if(cap.join("/")!==expected.join("/"))throw Error("corner cap");
 corners.push({kind,values:vals,maximum:cap});}
console.log(JSON.stringify({cube:hyp,corners},null,2));
