import {tenHueCharts} from './ten-hue-capacity-charts.mjs';
const {rows,hits}=tenHueCharts(22);if(hits.length)throw Error('surviving 22-digit palette');console.log(JSON.stringify(rows,null,2));
