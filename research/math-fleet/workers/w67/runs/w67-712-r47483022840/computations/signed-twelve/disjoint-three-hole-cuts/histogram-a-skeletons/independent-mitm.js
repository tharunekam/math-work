function meetInMiddleA(model){
 const domains=model.domains,order=[0,1,2,3,4,5].sort((a,b)=>domains[a].length-domains[b].length);
 const partitions=[];
 for(let i=1;i<5;i++)for(let j=i+1;j<6;j++){
   const left=[0,i,j],right=[0,1,2,3,4,5].filter(v=>!left.includes(v));
   const prod=arr=>arr.reduce((n,k)=>n*domains[k].length,1);
   partitions.push({left,right,score:prod(left)+prod(right)});
 }
 partitions.sort((a,b)=>a.score-b.score);
 const {left,right}=partitions[0];
 const vector=state=>Array.from({length:12},(_,i)=>i<6?(state.send>>i&1):(state.receive>>(i-6)&1));
 const power=Array.from({length:12},(_,i)=>4**i);
 const packed=domains.map(domain=>domain.map(state=>{
   const val=vector(state);
   return {code:val.reduce((s,x,i)=>s+x*power[i],0),value:val,pairs:model.pairData.map(({u,v})=>Number(Boolean((state.send>>u&1)&&(state.send>>v&1))))};
 }));
 const target=model.lowIn.concat(model.lowOut),map=new Map();
 let firstTriples=0,secondTriples=0,matchingMarginals=0,compatible=0;
 for(const a of packed[left[0]])for(const b of packed[left[1]])for(const c of packed[left[2]]){
   firstTriples++;
   const code=a.code+b.code+c.code,counts=a.pairs.map((value,p)=>value+b.pairs[p]+c.pairs[p]);
   if(!map.has(code))map.set(code,[]);
   map.get(code).push(counts);
 }
 for(const a of packed[right[0]])for(const b of packed[right[1]])for(const c of packed[right[2]]){
   secondTriples++;
   let complement=0,ok=true;
   for(let i=0;i<12;i++){
    const missing=target[i]-a.value[i]-b.value[i]-c.value[i];
    if(missing<0||missing>3){ok=false;break;}
    complement+=missing*power[i];
   }
   if(!ok)continue;
   const bucket=map.get(complement);
   if(!bucket)continue;
   matchingMarginals+=bucket.length;
   for(const other of bucket){
     let pass=true;
     for(let p=0;p<15;p++){
       const count=other[p]+a.pairs[p]+b.pairs[p]+c.pairs[p];
       if(count<model.pairData[p].min||count>model.pairData[p].max){pass=false;break;}
     }
     if(pass)compatible++;
   }
 }
 return {firstTriples,secondTriples,matchingMarginals,compatible};
}
module.exports=meetInMiddleA;
