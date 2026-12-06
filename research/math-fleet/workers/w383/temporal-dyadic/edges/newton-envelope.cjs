'use strict';
function greatestOR(a,b){let m=a>b?a:b,last=0;while((1n<<BigInt(last))<=m)last++;let states=[[true,true]],result=0n;for(let j=last-1;j>=0;j--){let A=Number((a>>BigInt(j))&1n),B=Number((b>>BigInt(j))&1n),out=[[],[]];for(let [u,v] of states)for(let x=0;x<=(u?A:1);x++)for(let y=0;y<=(v?B:1);y++){let e=[u&&x===A,v&&y===B];if(!out[x|y].some(w=>w[0]===e[0]&&w[1]===e[1]))out[x|y].push(e)}let w=+!!out[1].length;result|=BigInt(w)<<BigInt(j);states=out[w]}return result}
function check(){
 const bounds=[0n,1n],bonuses=[];
 for(let j=2;j<=130;j++)bounds.push(1n+greatestOR(bounds[j-1],bounds[j-2]));
 let H=1n,j=1;
 while(j<129){
  if(bounds[j]!==H)throw Error('power frontier');
  let deficit=H-bounds[j-1];
  if(bounds[j+1]!==2n*H-deficit+1n)throw Error('first frontier');
  if(deficit===1n){bonuses.push({exponent:H.toString(2).length-1,column:j});j++}
  else{if(bounds[j+2]!==2n*H)throw Error('second frontier');j+=2;}
  H*=2n;
 }
 function toggle(S,x){if(S.has(x))S.delete(x);else S.add(x)}
 // Time Newton support for the actual singleton edge from exact driver recursion.
 let prev2=new Set(),prev=new Set([0]),records=[];
 for(let d=1;d<=27;d++){
  let next=new Set(prev);for(const v of prev2)toggle(next,v);
  for(const a of prev)for(const b of prev2)toggle(next,a|b);
  next=new Set([...next].map(t=>t+1));
  let hi=0;for(const n of next)hi=Math.max(hi,n);
  if(BigInt(hi)>bounds[d])throw Error('Newton envelope');
  records.push({depth:d,newton_max:hi,period:2**Math.ceil(Math.log2(hi+1)),envelope:String(bounds[d])});
  prev2=prev;prev=next;
 }
 return {bounds:bounds.slice(0,35).map(String),verified_bonus_exponents:bonuses,singleton:records};
}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(check(),null,2));
