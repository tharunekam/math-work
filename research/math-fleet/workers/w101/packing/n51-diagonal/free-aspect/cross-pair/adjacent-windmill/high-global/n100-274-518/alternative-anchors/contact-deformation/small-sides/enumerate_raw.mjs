import {enumerateFrames} from '../exact_frames.mjs';
export const enumerateRaw=(reps,start,count)=>{
 const order=reps.map((r,i)=>i).sort((a,b)=>reps[a][4].length-reps[b][4].length||a-b),targets=[118,166,250,274,350,470];
 const scan=enumerateFrames;
 let rows=[],seen=new Set(),cap=[],samples=0,controls=0,current,checks=0;
 function describe(s,id){const lab=id.split(',').map(Number);if(lab.at(-1)>100||lab.some((k,j)=>j&&lab[j-1]===k))return null;return s+'/'+lab.reduce((q,k)=>q|(1n<<BigInt(k-1)),0n).toString(16);}
 const out={has(s,id){let key=describe(s,id);return key===null||seen.has(key);},add(s,id,board){let key=describe(s,id);if(!key||seen.has(key))return;seen.add(key);let sign=board.reduce((m,t,j)=>m|(BigInt(t[3]>t[4])<<BigInt(j)),0n);rows.push([s,key.split('/')[1],current,sign.toString(16)]);}};
 for(const i of order.slice(start,start+count)){
   current=i;const b=reps[i],side=b[3],p=b[4].map(t=>t.slice(1)),d=scan(p,side,targets,out,100000);
   for(const [s,total,tried,...rest] of d.rows){samples+=total;checks+=tried;if(tried!==total)cap.push([i,s,tried,total]);}
   if(targets.includes(side)&&b[4].every(t=>t[0]<=100)&&new Set(b[4].map(t=>t[0])).size===b[4].length){controls++;if(!d.originals.includes(side)&&!cap.some(r=>r[0]===i&&r[1]===side))throw Error('lost original '+i);}
 }
 return {start,count,orientationCandidates:samples,checked:checks,capped:cap,eligibleOriginalControls:controls,rows};
};
