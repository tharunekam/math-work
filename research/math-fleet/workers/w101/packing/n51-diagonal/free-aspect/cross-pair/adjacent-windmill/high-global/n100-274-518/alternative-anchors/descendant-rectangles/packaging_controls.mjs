export function panelControls(total=350) {
 let state=0x314229;
 const rand=n=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return (state>>>8)%n;};
 function solve(side,panels){
   const full=(1<<side)-1,rows=Array(side).fill(0);
   let nodes=0;
   function visit(rem){
     nodes++;
     if(!rem)return rows.every(r=>r===full);
     let y=rows.findIndex(v=>v!==full);
     const gap=full^rows[y],x=31-Math.clz32(gap&-gap);
     for(let mask=rem;mask;mask&=mask-1){
       const i=31-Math.clz32(mask&-mask),[a,b]=panels[i];
       for(const [w,h]of a===b?[[a,b]]:[[a,b],[b,a]]){
         if(x+w>side||y+h>side)continue;
         const occupied=((1<<w)-1)<<x;
         if(rows.slice(y,y+h).some(r=>r&occupied))continue;
         for(let j=y;j<y+h;j++)rows[j]|=occupied;
         if(visit(rem^(1<<i)))return true;
         for(let j=y;j<y+h;j++)rows[j]^=occupied;
       }
     }
     return false;
   }
   return {answer:visit(2**panels.length-1),nodes};
 }
 const cases=[];
 for(let k=0;k<total;k++){
   const side=7,panels=[[side,side]],n=3+rand(7);
   while(panels.length<n){
     let i=rand(panels.length),[w,h]=panels[i];
     if(w*h===1)continue;
     const horizontal=w===1||h>1&&rand(2)===0;
     const d=horizontal?h:w,cut=1+rand(d-1);
     panels.splice(i,1,...(horizontal?[[w,cut],[w,h-cut]]:[[cut,h],[w-cut,h]]));
   }
   if(k%3)for(let i=0;i<panels.length;i++)if(rand(3)!==0){
     const a=panels[i][0]*panels[i][1],dims=[];
     for(let c=1;c*c<=a;c++)if(a%c===0&&a/c<=side)dims.push([c,a/c]);
     panels[i]=dims[rand(dims.length)];
   }
   cases.push({id:-1000-k,panels,...solve(side,panels)});
 }
 return cases;
}
