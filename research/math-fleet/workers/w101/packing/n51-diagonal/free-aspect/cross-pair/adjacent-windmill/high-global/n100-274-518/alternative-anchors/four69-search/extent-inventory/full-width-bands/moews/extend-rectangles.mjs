export function extendRectangleClosure(side, base, donors, options={}) {
 const rows=base.map(([w,h,hex,recipe])=>[w,h,BigInt('0x'+hex),recipe]);
 const keys=new Set(rows.map(r=>r[0]+':'+r[1]+':'+r[2].toString(16)));
 const bySide=Array.from({length:side+1},()=>new Map());
 function parts(r){return r[0]===r[1]?[[r[0],r[1]]]:[[r[0],r[1]],[r[1],r[0]]];}
 function register(i){const r=rows[i];for(const [edge,rest]of parts(r)){
  let group=bySide[edge].get(rest);if(!group){group={ids:[],required:r[2]};bySide[edge].set(rest,group);}
  group.ids.push(i);group.required&=r[2];}}
 function insert(w,h,m,recipe){if(w>h)[w,h]=[h,w];if(h>side)return;const k=w+':'+h+':'+m.toString(16);if(keys.has(k))return;keys.add(k);rows.push([w,h,m,recipe]);}
 for(let i=0;i<base.length;i++)register(i);
 for(const [w,h,hex,line,joint,gray,scale]of donors)insert(w,h,BigInt('0x'+hex),['moews',line,joint,gray,scale]);
 const seeds=rows.length-base.length;let groupTrials=0,individuals=0,positive=0,limited=false;
 for(let i=base.length;i<rows.length;i++){
  if(rows.length>(options.maxRows??1000000)){limited=true;break;}
  const r=rows[i],m=r[2];for(const [edge,rest]of parts(r))for(const [other,group]of bySide[edge]){
   if(rest+other>side)continue;groupTrials++;if(m&group.required)continue;
   for(const h of group.ids){individuals++;const u=rows[h][2];if(m&u)continue;
    positive++;insert(edge,rest+other,m|u,['join',i,h,edge]);}}
  register(i);
 }
 const wide=[];for(let i=base.length;i<rows.length;i++){const r=rows[i];if(r[1]===side)wide.push([r[0],r[2].toString(16),i]);}
 return {base:base.length,seeds,total:rows.length,limited,groupTrials,individuals,positive,wide,rows};
}