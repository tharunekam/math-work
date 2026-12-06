export function panelControls(boards,earlyWidths,intervalSupports) {
 let layouts=0,events=0,largest=0,merges=0;
 for(const b of boards){
   const blocks=b.tiles.map(p=>p.slice());
   for(;;){
     if(blocks.length<=31){
       for(const flip of [false,true]){
         const tiled=blocks.map(([id,x,y,w,h])=>flip?[id,y,x,h,w]:[id,x,y,w,h]);
         const order=tiled.map(([id,x,y,w,h])=>[id,Math.min(w,h),Math.max(w,h)]).sort((a,b)=>b[1]-a[1]||b[2]-a[2]);
         const dirs=order.map(([,v,w])=>v===w?[[v,w]]:[[v,w],[w,v]]),ks=order.map(p=>p[1]);
         const early=earlyWidths(ks,250,dirs),continuous=intervalSupports(ks,{directions:dirs}),ids=new Map(order.map((p,i)=>[p[0],i]));
         for(const y of [...new Set(tiled.map(p=>p[2]))].filter(a=>a>0)){
           const end=new Uint16Array(b.side+1);let rem=0;
           for(const [id,x,start,w,h]of tiled)if(start<y)end[start+h]+=w;else rem|=1<<ids.get(id);
           const cache=new Map,can=(mask,g)=>{
             if(!cache.has(mask)){let v=1n;for(let m=mask;m;m&=m-1){
               const bit=m&-m,i=31-Math.clz32(bit);let out=v;for(const [w]of dirs[i])out|=v<<BigInt(w);v=out;
             }cache.set(mask,v);}
             return Boolean(cache.get(mask)&(1n<<BigInt(g)));
           };
           if(!early.apply(y,rem,end,can)||!continuous.apply(y,rem,end,can))throw Error('physical panel event rejected');
           events++;
         }
         layouts++;largest=Math.max(largest,blocks.length);
       }
     }
     let joined=false;
     for(let i=1;i<blocks.length&&!joined;i++)for(let j=0;j<i;j++){
       const [id,x,y,w,h]=blocks[i],[q,X,Y,W,H]=blocks[j];
       if(y===Y&&h===H&&(x+w===X||X+W===x)){blocks[j]=[q,Math.min(x,X),y,w+W,h];joined=true;}
       else if(x===X&&w===W&&(y+h===Y||Y+H===y)){blocks[j]=[q,x,Math.min(y,Y),w,h+H];joined=true;}
       if(joined){blocks.splice(i,1);merges++;break;}
     }
     if(!joined)break;
   }
 }
 return {layouts,events,largest,merges};
}
