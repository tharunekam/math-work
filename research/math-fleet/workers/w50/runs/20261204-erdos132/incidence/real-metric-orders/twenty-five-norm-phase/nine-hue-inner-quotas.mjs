import {binary,three,four,five,pentagonCenter} from "./classified-inner-spectra.mjs";
const [totalSites,quota,diameterCap,ordinaryCap,totalHues=9]=process.argv.slice(2).map(Number);
if(![totalSites,quota,diameterCap,ordinaryCap].every(Number.isInteger)||totalSites<20||![8,9,10].includes(totalHues))throw Error("expected site count, minimum ordinary mass, maximum diameter mass and maximum ordinary mass");
const two=m=>m*(m-1)/2, total=two(totalSites),unitTable=[0,0,1,3,5,7,9,12,14,18,20,23,27,30,33,37,41,43,46,50,54,57],
 unit=m=>unitTable[m]??two(m),g=[1,3,5,7,9,12,13,16,33],
 minimum=m=>{const i=g.findIndex(max=>m<=max);return i<0?9:i;},
 bank=n=>n>=8?4:n>=6?3:n>=4?2:n>=2?1:0;
let scalar=0,classified=0;const remaining=[];
function fixedPool(k,M){
 if(k===2&&(M===4||M===5))return binary.map(x=>x[1]);
 if(k===3&&M===6)return[three,pentagonCenter];
 if(k===3&&M===7)return[three];
 if(k===4&&(M===8||M===9))return[four];
 if(k===5&&(M===11||M===12))return[five];
 return [];
}
function canPay(k,w,pool){
 if(!pool.length)return true;
 const order=w.filter(m=>m>1).reverse();
 for(const rows of pool){
  const upper=Array.from({length:order.length+1},()=>Array(k).fill(0));
  for(let i=order.length-1;i>=0;i--)for(let j=0;j<k;j++)upper[i][j]=upper[i+1][j]+Math.max(...rows[order[i]].map(r=>r[j]));
  function visit(i,sums,seenD,seenOdd){
   if(sums[k-1]>diameterCap||sums.slice(0,-1).some((v,j)=>v>ordinaryCap||v+upper[i][j]<quota))return false;
   if(i===order.length)return true;
   for(const row of rows[order[i]]){
    if((row[k-1]&&seenOdd)||(row[k]&&seenD))continue;
    if(visit(i+1,sums.map((v,j)=>v+row[j]),seenD||Boolean(row[k-1]),seenOdd||Boolean(row[k])))return true;
   }return false;
  }if(visit(0,Array(k).fill(0),false,false))return true;
 }return false;
}
function manyTriangles(w,k,c,E){
 if(k!==2||w.at(-1)>5)return false;
 const threeCount=w.filter(m=>m===3).length,fours=w.filter(m=>m===4).length,fives=w.filter(m=>m===5).length;
 const localCap=Math.min(diameterCap,E-quota);
 if(fives){
  const guaranteed=Math.max(0,threeCount-(localCap-5*fives));
  return 4*bank(guaranteed)>c;
 }
 // Either there is a short rhombus (then every four-site digit is one),
 // or each four-site digit costs at least two diameter edges.
 const withR=fours?fours+Math.max(0,threeCount-(localCap-fours)):0;
 const withoutR=Math.max(0,threeCount-(localCap-2*fours));
 const mixed=(fours&&withR>1)?Math.max(bank(fours),Math.ceil((withR-1)/6)):0;
 const rich=4*bank(withR)+bank(fours)+mixed+Math.max(0,bank(w.length)-bank(withR));
 return (!fours||rich>c)&&(localCap<2*fours||4*bank(withoutR)>c);
}
function visit(w,left,first){
 if(left){for(let m=first;m<=left;m++)visit([...w,m],left-m,m);return;}
 const s=w.length,M=w.at(-1);
 if(s<2||s>=16||M===1)return;
 const E=w.reduce((a,m)=>a+two(m),0),U=w.reduce((a,m)=>a+unit(m),0),second=w.reduce((a,m)=>a+Math.min(unit(m),Math.floor(3*m/2)),0);
 for(let k=minimum(M);k<=totalHues-minimum(s);k++){
  const c=totalHues-k,reserve=w.reduce((a,m)=>a+Math.max(0,Number(minimum(m)>=k),two(m)-(k-1)*unit(m),m-g[k-1]),0);
  if(c<1||(c===1&&M>2*k+1)||reserve>diameterCap||E<Math.max(1,reserve)+(k-1)*quota||E>(k-1)*ordinaryCap+diameterCap||total-E<c*quota||total-E>c*ordinaryCap||k>1&&(U<quota||second<quota))continue;
  scalar++;if(!canPay(k,w,fixedPool(k,M)))continue;
  classified++;if(!manyTriangles(w,k,c,E))remaining.push({w,k,c,E});
 }
}
visit([],totalSites,1);
console.log(JSON.stringify({totalSites,totalHues,quota,diameterCap,ordinaryCap,scalar,classified,remaining},null,2));
