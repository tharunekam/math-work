import {earlyWidths} from '../../../medium-geometry/continuations/early_widths.mjs';
import {intervalSupports} from '../../../medium-geometry/continuations/interval_supports.mjs';

export function eventGateFactory(boxes,dirs){const ks=boxes.map(p=>p[1]),a=earlyWidths(ks,90,dirs),b=intervalSupports(ks,{directions:dirs});return {apply(x,mask,ends,can){return a.apply(x,mask,ends,can)&&b.apply(x,mask,ends,can);},stats:{early:a.stats,continuous:b.stats}};}
