function primeList(x){const p=[];for(let n=2;n<=x;n++)if(p.every(q=>n%q))p.push(n);return p}
function tuples(ps){
 const rows=[];function add(i,mask,d,count){if(i===ps.length){rows.push({mask,d,count});return}add(i+1,mask,d,count);add(i+1,mask|(1<<i),d*ps[i],count+1)}add(0,0,1,0);return rows;
}
function test(){
 const ps=primeList(11),sets=tuples(ps);let local=0,moments=0,full=0;
 for(let a=0;a<2310;a++){const residues=ps.map(p=>a%p),counts=new Uint16Array(sets.length),values=Array(6).fill(0);
  for(let H=1;H<=32;H++){let hit=0;for(let i=0;i<ps.length;i++)if(H%ps[i]===residues[i])hit|=1<<i;
   const bySize=Array(6).fill(0),lower=Array(6).fill(0),upper=Array(6).fill(0);
   for(const T of sets){const id=T.mask;if((id&hit)===id)counts[id]++;let expected=((H-a%T.d)%T.d+T.d)%T.d;
    if((expected===0)!==((id&hit)===id))throw Error("wrong CRT congruence");const floor=Math.floor(H/T.d);
    if(counts[id]<floor||counts[id]>floor+1)throw Error("wrong class count");bySize[T.count]+=counts[id];lower[T.count]+=floor;upper[T.count]+=floor+1;local++;}
   let pop=ps.filter((_,k)=>(hit&(1<<k))!==0).length;
   for(let j=0;j<=5;j++){let n=1;for(let z=1;z<=j;z++)n=n*(pop-z+1)/z;values[j]+=n;if(values[j]!==bySize[j]||values[j]<lower[j]||values[j]>upper[j])throw Error("wrong moment");moments++;}
   if(H===32)full++;
  }
 }
 const bounds=[];
 for(const x of [5,7,11,13,17,19,23,29,31]){const p=primeList(x),rows=tuples(p),first={};for(let H=1;H<=3000;H++){const lower=Array(6).fill(0),upper=Array(6).fill(0);for(const T of rows){if(T.count>5)continue;const f=Math.floor(H/T.d);lower[T.count]+=f;upper[T.count]+=f+1}
   let score=0;for(let j=0;j<=5;j++){score+=j%2?-upper[j]:lower[j];if(j%2&&score>0&&!(j in first))first[j]={H,score}}
   if(first[3]&&first[5])break;}
  bounds.push({x,first_positive_lengths:first});
 }
 return {prime_set:ps,all_assignments:full,intersection_congruence_and_count_checks:local,binomial_moment_checks:moments,bounds};
}
console.log(JSON.stringify(test(),null,2));
