export function fixedWidthWindmills(width,heightLimit,pool,options={}) {
 const groups=new Map(),byWidth=Array.from({length:width+1},()=>[]),byHeight=Array.from({length:heightLimit+1},()=>[]),code=(w,h)=>w*1024+h;
 const keys=new Set(),out=[],stats={geometries:0,requiredConflict:0,visits:0,positiveArrangements:0};
 for(let i=0;i<pool.length;i++){const [a,b,hex]=pool[i],m=BigInt("0x"+hex);
  for(const [w,h]of a===b?[[a,b]]:[[a,b],[b,a]]){
   if(w>=width||h>=heightLimit)continue;const key=code(w,h);let group=groups.get(key);
   if(!group){group={w,h,required:m,items:[]};groups.set(key,group);byWidth[w].push(group);byHeight[h].push(group);}
   group.required&=m;group.items.push([i,m]);
  }
 }
 for(const bottom of groups.values()){const w=bottom.w,b=bottom.h,d=width-w;
  for(const right of byWidth[d]){if(bottom.required&right.required)continue;const br=bottom.required|right.required;const q=right.h-b;if(q<=0)continue;
   for(const center of byHeight[q]){const g=center.w,A=w-g;if(A<=0||(center.required&br))continue;const brc=br|center.required;
    const tops=byWidth[g+d];for(const top of tops){if(brc&top.required)continue;const t=top.h,H=right.h+t;
     if(H>heightLimit||options.height!==undefined&&H!==options.height)continue;
     const left=groups.get(code(A,q+t));if(!left)continue;stats.geometries++;
     const five=[center,bottom,right,top,left];let required=0n,conflict=false;
     for(const group of five){if(required&group.required){conflict=true;break;}required|=group.required;}
     if(conflict){stats.requiredConflict++;continue;}
     const choices=five.map(group=>group.items.filter(([,m])=>(m&(required^group.required))===0n)),ord=choices.map((_,j)=>j).sort((i,j)=>choices[i].length-choices[j].length),which=Array(5);
     if(!choices[ord[0]].length)continue;
     function search(s,used){if(s===5){
       stats.positiveArrangements++;const hex=used.toString(16),key=H+":"+hex;
       if(!keys.has(key)){keys.add(key);out.push({w:width,h:H,mask:hex,indices:which.slice(),sizes:five.map(v=>[v.w,v.h]),origins:[[A,b],[0,0],[w,0],[A,b+q],[0,b]]});}return;}
      const j=ord[s];for(const [i,m]of choices[j]){stats.visits++;if(!(m&used)){which[j]=i;search(s+1,used|m);}}}
     search(0,0n);
    }
   }
  }
 }
 return{stats,groups:groups.size,out};
}