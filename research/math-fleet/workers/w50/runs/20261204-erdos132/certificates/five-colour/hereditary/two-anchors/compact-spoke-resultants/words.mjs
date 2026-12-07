export function decode(bank){
 const chars="0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz-_";
 const shape=bank.phase_factors.split(".").map(w=>{
  if(w.length%2)throw Error("invalid factor word");const a=[];
  for(let j=0;j<w.length;j+=2){const t=({0:"zero",a:"linear",b:"negative",c:"square"})[w[j]],n=parseInt(w[j+1],36);if(!t||!Number.isInteger(n)||n<0||n>=bank.m)throw Error("invalid phase factor");a.push([t,n]);}return a;
 });
 const parts=bank.proved_sites.split("."),L=bank.m+(bank.m>>1),res=[];let pos=0,slot=0,j=-1;
 while(pos<bank.anchor_shapes.length){if(bank.anchor_shapes[pos]===":"){const end=bank.anchor_shapes.indexOf("=",pos);if(end<0)throw Error("missing separator");j=parseInt(bank.anchor_shapes.slice(pos+1,end),36);pos=end+1;}else j++;
  const index=parseInt(bank.anchor_shapes.slice(pos,pos+2),36);pos+=2;
  if(j<0||j>=L*L||!shape[index]||slot>=parts.length)throw Error("unbound anchor");
  const group=[...parts[slot++]].map(v=>chars.indexOf(v)-4);
  if(!group.length||new Set(group).size!==group.length||group.some(t=>t< -3||t===-4||t>=bank.m))throw Error("invalid selected sites");
  for(const siteID of group)res.push({anchor:[bank.m>>1,Math.floor(j/L),j%L],siteID,phase:shape[index]});
 }
 if(slot!==parts.length)throw Error("incorrect table length");return res;
}