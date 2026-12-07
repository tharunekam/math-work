function auditFixedSignature(rows) {
 const N=12,points=Array.from({length:N},(_,i)=>i);
 const pop=n=>{let k=0;while(n){n&=n-1;k++;}return k;};
 const ranges=points.map(i=>{let xs=[];for(let mask=0;mask<4096;mask++)if(!(mask&(1<<i))){
   const byDegree=Array(7).fill(0);for(const j of points)if(mask&(1<<j))byDegree[rows[j].d]++;
   if(byDegree.every((x,k)=>x===rows[i].input[k]))xs.push(mask);
 }return xs;});
 let nodes=0,failedPairs=0,failedRows=0;
 function test(i,iv,j,jv){
   let ij=Number(!!(jv&(1<<i))),ji=Number(!!(iv&(1<<j)));
   if(ij&&ji)return [];
   const f=pop(iv&jv)+ij*(rows[i].d-1)+ji*(rows[j].d-1),ans=[];
   for(let holes=0;holes<=Math.min(rows[i].h,rows[j].h);holes++){
     const loss=f+2*holes-4;if(loss>=0&&loss<=4)ans.push(25*ij+5*holes+loss);
   }
   return ans;
 }
 function allowed(i,iv,domains) {
   let choices=[];
   for(let j=N-1;j>=0;j--)if(i!==j){
     const set=new Set();for(const jv of domains[j])for(const v of test(i,iv,j,jv))set.add(v);
     if(!set.size){failedPairs++;return false;}choices.push(Array.from(set));
   }
   choices.sort((a,b)=>a.length-b.length);
   const sums=new Set([0]);
   for(const opts of choices){
     const nx=new Set();for(const x of sums)for(const y of opts){
       if(x%5+y%5>4)continue;
       if(Math.floor(x/5)%5+Math.floor(y/5)%5>2*rows[i].h)continue;
       if(Math.floor(x/25)+Math.floor(y/25)>rows[i].d)continue;
       nx.add(x+y);
     }
     if(!nx.size){failedRows++;return false;}sums.clear();for(const x of nx)sums.add(x);
   }
   return sums.has(25*rows[i].d+10*rows[i].h+4);
 }
 function search(domains){
   nodes++;
   for(;;){
     let changed=false;
     for(let i=N-1;i>=0;i--){
       const old=domains[i],next=old.filter(x=>allowed(i,x,domains));
       if(!next.length)return false;domains[i]=next;changed||=old.length!==next.length;
     }if(!changed)break;
   }
   let best=-1;for(let i=N-1;i>=0;i--)if(domains[i].length>1&&(best===-1||domains[i].length<domains[best].length))best=i;
   if(best===-1)return true;
   for(const m of domains[best].slice().reverse()){const d=domains.slice();d[best]=[m];if(search(d))return true;}
   return false;
 }
 const possible=search(ranges);return {possible,nodes,failedPairs,failedRows};
}
module.exports={auditFixedSignature};
