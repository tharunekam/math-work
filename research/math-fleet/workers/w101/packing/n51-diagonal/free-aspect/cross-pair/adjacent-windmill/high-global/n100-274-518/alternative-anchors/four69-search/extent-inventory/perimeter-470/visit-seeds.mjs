export function runPerimeters(generator,complete,labels,start,count,cap,side=470){
 const outputs=[];for(let trial=start;trial<start+count;trial++){let s=(Math.imul(trial+1,2654435761)^41831045)>>>0;const random=()=>((s=(Math.imul(s,1664525)+1013904223)>>>0)/4294967296);
 const p=generator(side,labels,random);if(!p){outputs.push({trial,status:"invalid_perimeter"});continue;}
 const {answer,...result}=complete(side,labels,p.fixed,{cap});outputs.push({trial,boundary:p.fixed.length,...result,...(answer?{answer}:{} )});if(answer)break;}return outputs;
}