async function relayTemplates(){
 function triangle(w,d){for(let i=0;i<d;i++)w=(w^((w>>>1)|(w>>>2)))>>>0;return w;}
 const cases=[{known:11,full:24,initial:1911,ticks:9,result:8,read:(w,y)=>(y>>>5)&1,forbidden:1},
              {known:10,full:20,initial:524,ticks:8,result:10,read:(w,y)=>(w>>>11)&1,forbidden:0}];
 const result=[];
 for(const item of cases){const size=2**item.known,mask=size-1,bad=new Uint8Array(size),counts=[0,0];
    for(let w=0;w<2**item.full;w++){const x=triangle(w,item.ticks);if((x&15)!==item.result)continue;
       const bit=item.read(w,x);if((w&mask)===item.initial)counts[bit]++;if(bit===item.forbidden)bad[w&mask]=1;
       if(w%1048576===0)await new Promise(r=>setTimeout(r,0));
    }
    let minimal=item.known+1,masks=[];
    for(let pattern=0;pattern<size;pattern++){let ok=true;for(let w=0;w<size;w++)if(bad[w]&&((w^item.initial)&pattern)===0){ok=false;break;}
       if(!ok)continue;const used=pattern.toString(2).replaceAll("0","").length;if(used<minimal){minimal=used;masks=[];}if(used===minimal)masks.push(pattern);
    }
    result.push({known:item.known,width:item.full,ticks:item.ticks,source:item.initial,target:item.result,forbidden:item.forbidden,
      total:2**item.full,target_matches_for_source:counts,relevant_initials:bad.reduce((a,b)=>a+b,0),
      minimum_fixed_initial_bits:minimal,optimal_masks:masks,optimal_descriptions:masks.map(mask=>Array.from({length:item.known},(_,i)=>((mask>>i)&1)?String((item.initial>>i)&1):".").join(""))});
 }return result;
}
console.log(JSON.stringify(await relayTemplates(),null,2));
