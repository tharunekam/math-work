import Case10Part000
import Case10Part001
import Case10Part002
import Case10Part003
import Case10Part004
import Case10Part005
import Case10Part006
import Case10Part007
import Case10Part008
import Case10Part009
import Case10Part010
import Case10Part011
import Case10Part012
import Case10Part013
import Case10Part014
import Case10Part015
import Case10Part016
import Case10Part017
import Case10Part018
import Case10Part019
import Case10Part020
import Case10Part021
import Case10Part022
import Case10Part023
import Case10Part024
import Case10Part025
import Case10Part026
import Case10Part027
import Case10Part028
import Case10Part029
import Case10Part030
import Case10Part031
import Case10Part032
import Case10Part033
import Case10Part034
import Case10Part035
import Case10Part036
import Case10Part037
import Case10Part038
import Case10Part039
import Case10Part040
import Case10Part041
import Case10Part042
import Case10Part043
import Case10Part044
import Case10Part045
import Case10Part046
import Case10Part047
import Case10Part048
import Case10Part049
import Case10Part050
import Case10Part051
import Case10Part052
import Case10Part053
import Case10Part054
import Case10Part055
import Case10Part056
import Case10Part057
import Case10Part058
import Case10Part059
import Case10Part060
import Case10Part061
import Case10Part062
import Case10Part063
import Case10Part064
import Case10Part065
import Case10Part066
import Case10Part067
import Case10Part068
import Case10Part069
import Case10Part070
import Case10Part071
import Case10Part072
import Case10Part073
import Case10Part074
import Case10Part075
import Case10Part076
import Case10Part077
import Case10Part078

namespace Fleet687.Component.Case10
open Fleet687.Component
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem bounded1770 : Bounded primes 10 4423 domain1770 := by
  exact bounded_residues (p := 23) (by decide +kernel) (Fin.cases bounded1771 (Fin.cases bounded1772 (Fin.cases bounded1773 (Fin.cases bounded1774 (Fin.cases bounded1775 (Fin.cases bounded1776 (Fin.cases bounded1777 (Fin.cases bounded1778 (Fin.cases bounded1779 (Fin.cases bounded1780 (Fin.cases bounded1781 (Fin.cases bounded1782 (Fin.cases bounded1783 (Fin.cases bounded1784 (Fin.cases bounded1785 (Fin.cases bounded1786 (Fin.cases bounded1787 (Fin.cases bounded1788 (Fin.cases bounded1789 (Fin.cases bounded1790 (Fin.cases bounded1791 (Fin.cases bounded1792 (Fin.cases bounded1793 (fun impossible => Fin.elim0 impossible))))))))))))))))))))))))

private theorem bounded1769 : Bounded primes 10 4423 domain1769 := by
  apply bounded_cut (cut := 17687)
  · have checked : domain1769.all (fun n => decide (n ≤ 17687 ∨ 17687+10 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded1770
  · exact bounded1794

private theorem bounded1765 : Bounded primes 10 4423 domain1765 := by
  exact bounded_residues (p := 19) (by decide +kernel) (Fin.cases bounded1766 (Fin.cases bounded1767 (Fin.cases bounded1768 (Fin.cases bounded1769 (Fin.cases bounded1795 (Fin.cases bounded1796 (Fin.cases bounded1797 (Fin.cases bounded1798 (Fin.cases bounded1799 (Fin.cases bounded1800 (Fin.cases bounded1801 (Fin.cases bounded1802 (Fin.cases bounded1803 (Fin.cases bounded1804 (Fin.cases bounded1805 (Fin.cases bounded1806 (Fin.cases bounded1807 (Fin.cases bounded1808 (Fin.cases bounded1809 (fun impossible => Fin.elim0 impossible))))))))))))))))))))

private theorem bounded1698 : Bounded primes 10 4423 domain1698 := by
  exact bounded_residues (p := 31) (by decide +kernel) (Fin.cases bounded1699 (Fin.cases bounded1700 (Fin.cases bounded1701 (Fin.cases bounded1702 (Fin.cases bounded1703 (Fin.cases bounded1704 (Fin.cases bounded1705 (Fin.cases bounded1706 (Fin.cases bounded1707 (Fin.cases bounded1708 (Fin.cases bounded1709 (Fin.cases bounded1710 (Fin.cases bounded1711 (Fin.cases bounded1712 (Fin.cases bounded1713 (Fin.cases bounded1714 (Fin.cases bounded1715 (Fin.cases bounded1716 (Fin.cases bounded1717 (Fin.cases bounded1718 (Fin.cases bounded1719 (Fin.cases bounded1720 (Fin.cases bounded1721 (Fin.cases bounded1722 (Fin.cases bounded1723 (Fin.cases bounded1724 (Fin.cases bounded1725 (Fin.cases bounded1726 (Fin.cases bounded1727 (Fin.cases bounded1728 (Fin.cases bounded1729 (fun impossible => Fin.elim0 impossible))))))))))))))))))))))))))))))))

private theorem bounded1675 : Bounded primes 10 4423 domain1675 := by
  exact bounded_residues (p := 29) (by decide +kernel) (Fin.cases bounded1676 (Fin.cases bounded1677 (Fin.cases bounded1678 (Fin.cases bounded1679 (Fin.cases bounded1680 (Fin.cases bounded1681 (Fin.cases bounded1682 (Fin.cases bounded1683 (Fin.cases bounded1684 (Fin.cases bounded1685 (Fin.cases bounded1686 (Fin.cases bounded1687 (Fin.cases bounded1688 (Fin.cases bounded1689 (Fin.cases bounded1690 (Fin.cases bounded1691 (Fin.cases bounded1692 (Fin.cases bounded1693 (Fin.cases bounded1694 (Fin.cases bounded1695 (Fin.cases bounded1696 (Fin.cases bounded1697 (Fin.cases bounded1698 (Fin.cases bounded1730 (Fin.cases bounded1731 (Fin.cases bounded1732 (Fin.cases bounded1733 (Fin.cases bounded1734 (Fin.cases bounded1735 (fun impossible => Fin.elim0 impossible))))))))))))))))))))))))))))))

private theorem bounded1673 : Bounded primes 10 4423 domain1673 := by
  apply bounded_cut (cut := 13109)
  · have checked : domain1673.all (fun n => decide (n ≤ 13109 ∨ 13109+10 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded1674
  · exact bounded1675

private theorem bounded1630 : Bounded primes 10 4423 domain1630 := by
  exact bounded_residues (p := 43) (by decide +kernel) (Fin.cases bounded1631 (Fin.cases bounded1632 (Fin.cases bounded1633 (Fin.cases bounded1634 (Fin.cases bounded1635 (Fin.cases bounded1636 (Fin.cases bounded1637 (Fin.cases bounded1638 (Fin.cases bounded1639 (Fin.cases bounded1640 (Fin.cases bounded1641 (Fin.cases bounded1642 (Fin.cases bounded1643 (Fin.cases bounded1644 (Fin.cases bounded1645 (Fin.cases bounded1646 (Fin.cases bounded1647 (Fin.cases bounded1648 (Fin.cases bounded1649 (Fin.cases bounded1650 (Fin.cases bounded1651 (Fin.cases bounded1652 (Fin.cases bounded1653 (Fin.cases bounded1654 (Fin.cases bounded1655 (Fin.cases bounded1656 (Fin.cases bounded1657 (Fin.cases bounded1658 (Fin.cases bounded1659 (Fin.cases bounded1660 (Fin.cases bounded1661 (Fin.cases bounded1662 (Fin.cases bounded1663 (Fin.cases bounded1664 (Fin.cases bounded1665 (Fin.cases bounded1666 (Fin.cases bounded1667 (Fin.cases bounded1668 (Fin.cases bounded1669 (Fin.cases bounded1670 (Fin.cases bounded1671 (Fin.cases bounded1672 (Fin.cases bounded1673 (fun impossible => Fin.elim0 impossible))))))))))))))))))))))))))))))))))))))))))))

private theorem bounded1629 : Bounded primes 10 4423 domain1629 := by
  apply bounded_cut (cut := 17687)
  · have checked : domain1629.all (fun n => decide (n ≤ 17687 ∨ 17687+10 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded1630
  · exact bounded1736

private theorem bounded1623 : Bounded primes 10 4423 domain1623 := by
  exact bounded_residues (p := 23) (by decide +kernel) (Fin.cases bounded1624 (Fin.cases bounded1625 (Fin.cases bounded1626 (Fin.cases bounded1627 (Fin.cases bounded1628 (Fin.cases bounded1629 (Fin.cases bounded1737 (Fin.cases bounded1738 (Fin.cases bounded1739 (Fin.cases bounded1740 (Fin.cases bounded1741 (Fin.cases bounded1742 (Fin.cases bounded1743 (Fin.cases bounded1744 (Fin.cases bounded1745 (Fin.cases bounded1746 (Fin.cases bounded1747 (Fin.cases bounded1748 (Fin.cases bounded1749 (Fin.cases bounded1750 (Fin.cases bounded1751 (Fin.cases bounded1752 (Fin.cases bounded1753 (fun impossible => Fin.elim0 impossible))))))))))))))))))))))))

private theorem bounded1621 : Bounded primes 10 4423 domain1621 := by
  apply bounded_cut (cut := 12332)
  · have checked : domain1621.all (fun n => decide (n ≤ 12332 ∨ 12332+10 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded1622
  · exact bounded1623

private theorem bounded1541 : Bounded primes 10 4423 domain1541 := by
  exact bounded_residues (p := 31) (by decide +kernel) (Fin.cases bounded1542 (Fin.cases bounded1543 (Fin.cases bounded1544 (Fin.cases bounded1545 (Fin.cases bounded1546 (Fin.cases bounded1547 (Fin.cases bounded1548 (Fin.cases bounded1549 (Fin.cases bounded1550 (Fin.cases bounded1551 (Fin.cases bounded1552 (Fin.cases bounded1553 (Fin.cases bounded1554 (Fin.cases bounded1555 (Fin.cases bounded1556 (Fin.cases bounded1557 (Fin.cases bounded1558 (Fin.cases bounded1559 (Fin.cases bounded1560 (Fin.cases bounded1561 (Fin.cases bounded1562 (Fin.cases bounded1563 (Fin.cases bounded1564 (Fin.cases bounded1565 (Fin.cases bounded1566 (Fin.cases bounded1567 (Fin.cases bounded1568 (Fin.cases bounded1569 (Fin.cases bounded1570 (Fin.cases bounded1571 (Fin.cases bounded1572 (fun impossible => Fin.elim0 impossible))))))))))))))))))))))))))))))))

private theorem bounded1518 : Bounded primes 10 4423 domain1518 := by
  exact bounded_residues (p := 29) (by decide +kernel) (Fin.cases bounded1519 (Fin.cases bounded1520 (Fin.cases bounded1521 (Fin.cases bounded1522 (Fin.cases bounded1523 (Fin.cases bounded1524 (Fin.cases bounded1525 (Fin.cases bounded1526 (Fin.cases bounded1527 (Fin.cases bounded1528 (Fin.cases bounded1529 (Fin.cases bounded1530 (Fin.cases bounded1531 (Fin.cases bounded1532 (Fin.cases bounded1533 (Fin.cases bounded1534 (Fin.cases bounded1535 (Fin.cases bounded1536 (Fin.cases bounded1537 (Fin.cases bounded1538 (Fin.cases bounded1539 (Fin.cases bounded1540 (Fin.cases bounded1541 (Fin.cases bounded1573 (Fin.cases bounded1574 (Fin.cases bounded1575 (Fin.cases bounded1576 (Fin.cases bounded1577 (Fin.cases bounded1578 (fun impossible => Fin.elim0 impossible))))))))))))))))))))))))))))))

private theorem bounded1517 : Bounded primes 10 4423 domain1517 := by
  apply bounded_cut (cut := 16909)
  · have checked : domain1517.all (fun n => decide (n ≤ 16909 ∨ 16909+10 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded1518
  · exact bounded1579

private theorem bounded1499 : Bounded primes 10 4423 domain1499 := by
  exact bounded_residues (p := 43) (by decide +kernel) (Fin.cases bounded1500 (Fin.cases bounded1501 (Fin.cases bounded1502 (Fin.cases bounded1503 (Fin.cases bounded1504 (Fin.cases bounded1505 (Fin.cases bounded1506 (Fin.cases bounded1507 (Fin.cases bounded1508 (Fin.cases bounded1509 (Fin.cases bounded1510 (Fin.cases bounded1511 (Fin.cases bounded1512 (Fin.cases bounded1513 (Fin.cases bounded1514 (Fin.cases bounded1515 (Fin.cases bounded1516 (Fin.cases bounded1517 (Fin.cases bounded1580 (Fin.cases bounded1581 (Fin.cases bounded1582 (Fin.cases bounded1583 (Fin.cases bounded1584 (Fin.cases bounded1585 (Fin.cases bounded1586 (Fin.cases bounded1587 (Fin.cases bounded1588 (Fin.cases bounded1589 (Fin.cases bounded1590 (Fin.cases bounded1591 (Fin.cases bounded1592 (Fin.cases bounded1593 (Fin.cases bounded1594 (Fin.cases bounded1595 (Fin.cases bounded1596 (Fin.cases bounded1597 (Fin.cases bounded1598 (Fin.cases bounded1599 (Fin.cases bounded1600 (Fin.cases bounded1601 (Fin.cases bounded1602 (Fin.cases bounded1603 (Fin.cases bounded1604 (fun impossible => Fin.elim0 impossible))))))))))))))))))))))))))))))))))))))))))))

private theorem bounded1497 : Bounded primes 10 4423 domain1497 := by
  apply bounded_cut (cut := 12332)
  · have checked : domain1497.all (fun n => decide (n ≤ 12332 ∨ 12332+10 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded1498
  · exact bounded1499

private theorem bounded1486 : Bounded primes 10 4423 domain1486 := by
  exact bounded_residues (p := 23) (by decide +kernel) (Fin.cases bounded1487 (Fin.cases bounded1488 (Fin.cases bounded1489 (Fin.cases bounded1490 (Fin.cases bounded1491 (Fin.cases bounded1492 (Fin.cases bounded1493 (Fin.cases bounded1494 (Fin.cases bounded1495 (Fin.cases bounded1496 (Fin.cases bounded1497 (Fin.cases bounded1605 (Fin.cases bounded1606 (Fin.cases bounded1607 (Fin.cases bounded1608 (Fin.cases bounded1609 (Fin.cases bounded1610 (Fin.cases bounded1611 (Fin.cases bounded1612 (Fin.cases bounded1613 (Fin.cases bounded1614 (Fin.cases bounded1615 (Fin.cases bounded1616 (fun impossible => Fin.elim0 impossible))))))))))))))))))))))))

private theorem bounded1485 : Bounded primes 10 4423 domain1485 := by
  apply bounded_cut (cut := 17687)
  · have checked : domain1485.all (fun n => decide (n ≤ 17687 ∨ 17687+10 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded1486
  · exact bounded1617

private theorem bounded1481 : Bounded primes 10 4423 domain1481 := by
  exact bounded_residues (p := 19) (by decide +kernel) (Fin.cases bounded1482 (Fin.cases bounded1483 (Fin.cases bounded1484 (Fin.cases bounded1485 (Fin.cases bounded1618 (Fin.cases bounded1619 (Fin.cases bounded1620 (Fin.cases bounded1621 (Fin.cases bounded1754 (Fin.cases bounded1755 (Fin.cases bounded1756 (Fin.cases bounded1757 (Fin.cases bounded1758 (Fin.cases bounded1759 (Fin.cases bounded1760 (Fin.cases bounded1761 (Fin.cases bounded1762 (Fin.cases bounded1763 (Fin.cases bounded1764 (fun impossible => Fin.elim0 impossible))))))))))))))))))))

private theorem bounded1446 : Bounded primes 10 4423 domain1446 := by
  exact bounded_residues (p := 23) (by decide +kernel) (Fin.cases bounded1447 (Fin.cases bounded1448 (Fin.cases bounded1449 (Fin.cases bounded1450 (Fin.cases bounded1451 (Fin.cases bounded1452 (Fin.cases bounded1453 (Fin.cases bounded1454 (Fin.cases bounded1455 (Fin.cases bounded1456 (Fin.cases bounded1457 (Fin.cases bounded1458 (Fin.cases bounded1459 (Fin.cases bounded1460 (Fin.cases bounded1461 (Fin.cases bounded1462 (Fin.cases bounded1463 (Fin.cases bounded1464 (Fin.cases bounded1465 (Fin.cases bounded1466 (Fin.cases bounded1467 (Fin.cases bounded1468 (Fin.cases bounded1469 (fun impossible => Fin.elim0 impossible))))))))))))))))))))))))

private theorem bounded1444 : Bounded primes 10 4423 domain1444 := by
  apply bounded_cut (cut := 12332)
  · have checked : domain1444.all (fun n => decide (n ≤ 12332 ∨ 12332+10 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded1445
  · exact bounded1446

private theorem bounded1436 : Bounded primes 10 4423 domain1436 := by
  exact bounded_residues (p := 19) (by decide +kernel) (Fin.cases bounded1437 (Fin.cases bounded1438 (Fin.cases bounded1439 (Fin.cases bounded1440 (Fin.cases bounded1441 (Fin.cases bounded1442 (Fin.cases bounded1443 (Fin.cases bounded1444 (Fin.cases bounded1470 (Fin.cases bounded1471 (Fin.cases bounded1472 (Fin.cases bounded1473 (Fin.cases bounded1474 (Fin.cases bounded1475 (Fin.cases bounded1476 (Fin.cases bounded1477 (Fin.cases bounded1478 (Fin.cases bounded1479 (Fin.cases bounded1480 (fun impossible => Fin.elim0 impossible))))))))))))))))))))

private theorem bounded1432 : Bounded primes 10 4423 domain1432 := by
  exact bounded_residues (p := 17) (by decide +kernel) (Fin.cases bounded1433 (Fin.cases bounded1434 (Fin.cases bounded1435 (Fin.cases bounded1436 (Fin.cases bounded1481 (Fin.cases bounded1765 (Fin.cases bounded1810 (Fin.cases bounded1811 (Fin.cases bounded1812 (Fin.cases bounded1813 (Fin.cases bounded1814 (Fin.cases bounded1815 (Fin.cases bounded1816 (Fin.cases bounded1817 (Fin.cases bounded1818 (Fin.cases bounded1819 (Fin.cases bounded1820 (fun impossible => Fin.elim0 impossible))))))))))))))))))

private theorem bounded1382 : Bounded primes 10 4423 domain1382 := by
  exact bounded_residues (p := 31) (by decide +kernel) (Fin.cases bounded1383 (Fin.cases bounded1384 (Fin.cases bounded1385 (Fin.cases bounded1386 (Fin.cases bounded1387 (Fin.cases bounded1388 (Fin.cases bounded1389 (Fin.cases bounded1390 (Fin.cases bounded1391 (Fin.cases bounded1392 (Fin.cases bounded1393 (Fin.cases bounded1394 (Fin.cases bounded1395 (Fin.cases bounded1396 (Fin.cases bounded1397 (Fin.cases bounded1398 (Fin.cases bounded1399 (Fin.cases bounded1400 (Fin.cases bounded1401 (Fin.cases bounded1402 (Fin.cases bounded1403 (Fin.cases bounded1404 (Fin.cases bounded1405 (Fin.cases bounded1406 (Fin.cases bounded1407 (Fin.cases bounded1408 (Fin.cases bounded1409 (Fin.cases bounded1410 (Fin.cases bounded1411 (Fin.cases bounded1412 (Fin.cases bounded1413 (fun impossible => Fin.elim0 impossible))))))))))))))))))))))))))))))))

private theorem bounded1361 : Bounded primes 10 4423 domain1361 := by
  exact bounded_residues (p := 23) (by decide +kernel) (Fin.cases bounded1362 (Fin.cases bounded1363 (Fin.cases bounded1364 (Fin.cases bounded1365 (Fin.cases bounded1366 (Fin.cases bounded1367 (Fin.cases bounded1368 (Fin.cases bounded1369 (Fin.cases bounded1370 (Fin.cases bounded1371 (Fin.cases bounded1372 (Fin.cases bounded1373 (Fin.cases bounded1374 (Fin.cases bounded1375 (Fin.cases bounded1376 (Fin.cases bounded1377 (Fin.cases bounded1378 (Fin.cases bounded1379 (Fin.cases bounded1380 (Fin.cases bounded1381 (Fin.cases bounded1382 (Fin.cases bounded1414 (Fin.cases bounded1415 (fun impossible => Fin.elim0 impossible))))))))))))))))))))))))

private theorem bounded1355 : Bounded primes 10 4423 domain1355 := by
  exact bounded_residues (p := 19) (by decide +kernel) (Fin.cases bounded1356 (Fin.cases bounded1357 (Fin.cases bounded1358 (Fin.cases bounded1359 (Fin.cases bounded1360 (Fin.cases bounded1361 (Fin.cases bounded1416 (Fin.cases bounded1417 (Fin.cases bounded1418 (Fin.cases bounded1419 (Fin.cases bounded1420 (Fin.cases bounded1421 (Fin.cases bounded1422 (Fin.cases bounded1423 (Fin.cases bounded1424 (Fin.cases bounded1425 (Fin.cases bounded1426 (Fin.cases bounded1427 (Fin.cases bounded1428 (fun impossible => Fin.elim0 impossible))))))))))))))))))))

private theorem bounded1354 : Bounded primes 10 4423 domain1354 := by
  apply bounded_cut (cut := 7607)
  · have checked : domain1354.all (fun n => decide (n ≤ 7607 ∨ 7607+10 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded1355
  · exact bounded1429

private theorem bounded1322 : Bounded primes 10 4423 domain1322 := by
  exact bounded_residues (p := 23) (by decide +kernel) (Fin.cases bounded1323 (Fin.cases bounded1324 (Fin.cases bounded1325 (Fin.cases bounded1326 (Fin.cases bounded1327 (Fin.cases bounded1328 (Fin.cases bounded1329 (Fin.cases bounded1330 (Fin.cases bounded1331 (Fin.cases bounded1332 (Fin.cases bounded1333 (Fin.cases bounded1334 (Fin.cases bounded1335 (Fin.cases bounded1336 (Fin.cases bounded1337 (Fin.cases bounded1338 (Fin.cases bounded1339 (Fin.cases bounded1340 (Fin.cases bounded1341 (Fin.cases bounded1342 (Fin.cases bounded1343 (Fin.cases bounded1344 (Fin.cases bounded1345 (fun impossible => Fin.elim0 impossible))))))))))))))))))))))))

private theorem bounded1320 : Bounded primes 10 4423 domain1320 := by
  apply bounded_cut (cut := 3407)
  · have checked : domain1320.all (fun n => decide (n ≤ 3407 ∨ 3407+10 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded1321
  · exact bounded1322

private theorem bounded1241 : Bounded primes 10 4423 domain1241 := by
  exact bounded_residues (p := 31) (by decide +kernel) (Fin.cases bounded1242 (Fin.cases bounded1243 (Fin.cases bounded1244 (Fin.cases bounded1245 (Fin.cases bounded1246 (Fin.cases bounded1247 (Fin.cases bounded1248 (Fin.cases bounded1249 (Fin.cases bounded1250 (Fin.cases bounded1251 (Fin.cases bounded1252 (Fin.cases bounded1253 (Fin.cases bounded1254 (Fin.cases bounded1255 (Fin.cases bounded1256 (Fin.cases bounded1257 (Fin.cases bounded1258 (Fin.cases bounded1259 (Fin.cases bounded1260 (Fin.cases bounded1261 (Fin.cases bounded1262 (Fin.cases bounded1263 (Fin.cases bounded1264 (Fin.cases bounded1265 (Fin.cases bounded1266 (Fin.cases bounded1267 (Fin.cases bounded1268 (Fin.cases bounded1269 (Fin.cases bounded1270 (Fin.cases bounded1271 (Fin.cases bounded1272 (fun impossible => Fin.elim0 impossible))))))))))))))))))))))))))))))))

private theorem bounded1237 : Bounded primes 10 4423 domain1237 := by
  exact bounded_residues (p := 37) (by decide +kernel) (Fin.cases bounded1238 (Fin.cases bounded1239 (Fin.cases bounded1240 (Fin.cases bounded1241 (Fin.cases bounded1273 (Fin.cases bounded1274 (Fin.cases bounded1275 (Fin.cases bounded1276 (Fin.cases bounded1277 (Fin.cases bounded1278 (Fin.cases bounded1279 (Fin.cases bounded1280 (Fin.cases bounded1281 (Fin.cases bounded1282 (Fin.cases bounded1283 (Fin.cases bounded1284 (Fin.cases bounded1285 (Fin.cases bounded1286 (Fin.cases bounded1287 (Fin.cases bounded1288 (Fin.cases bounded1289 (Fin.cases bounded1290 (Fin.cases bounded1291 (Fin.cases bounded1292 (Fin.cases bounded1293 (Fin.cases bounded1294 (Fin.cases bounded1295 (Fin.cases bounded1296 (Fin.cases bounded1297 (Fin.cases bounded1298 (Fin.cases bounded1299 (Fin.cases bounded1300 (Fin.cases bounded1301 (Fin.cases bounded1302 (Fin.cases bounded1303 (Fin.cases bounded1304 (Fin.cases bounded1305 (fun impossible => Fin.elim0 impossible))))))))))))))))))))))))))))))))))))))

private theorem bounded1225 : Bounded primes 10 4423 domain1225 := by
  exact bounded_residues (p := 23) (by decide +kernel) (Fin.cases bounded1226 (Fin.cases bounded1227 (Fin.cases bounded1228 (Fin.cases bounded1229 (Fin.cases bounded1230 (Fin.cases bounded1231 (Fin.cases bounded1232 (Fin.cases bounded1233 (Fin.cases bounded1234 (Fin.cases bounded1235 (Fin.cases bounded1236 (Fin.cases bounded1237 (Fin.cases bounded1306 (Fin.cases bounded1307 (Fin.cases bounded1308 (Fin.cases bounded1309 (Fin.cases bounded1310 (Fin.cases bounded1311 (Fin.cases bounded1312 (Fin.cases bounded1313 (Fin.cases bounded1314 (Fin.cases bounded1315 (Fin.cases bounded1316 (fun impossible => Fin.elim0 impossible))))))))))))))))))))))))

private theorem bounded1224 : Bounded primes 10 4423 domain1224 := by
  apply bounded_cut (cut := 8761)
  · have checked : domain1224.all (fun n => decide (n ≤ 8761 ∨ 8761+10 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded1225
  · exact bounded1317

private theorem bounded1222 : Bounded primes 10 4423 domain1222 := by
  apply bounded_cut (cut := 4204)
  · have checked : domain1222.all (fun n => decide (n ≤ 4204 ∨ 4204+10 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded1223
  · exact bounded1224

private theorem bounded1123 : Bounded primes 10 4423 domain1123 := by
  exact bounded_residues (p := 29) (by decide +kernel) (Fin.cases bounded1124 (Fin.cases bounded1125 (Fin.cases bounded1126 (Fin.cases bounded1127 (Fin.cases bounded1128 (Fin.cases bounded1129 (Fin.cases bounded1130 (Fin.cases bounded1131 (Fin.cases bounded1132 (Fin.cases bounded1133 (Fin.cases bounded1134 (Fin.cases bounded1135 (Fin.cases bounded1136 (Fin.cases bounded1137 (Fin.cases bounded1138 (Fin.cases bounded1139 (Fin.cases bounded1140 (Fin.cases bounded1141 (Fin.cases bounded1142 (Fin.cases bounded1143 (Fin.cases bounded1144 (Fin.cases bounded1145 (Fin.cases bounded1146 (Fin.cases bounded1147 (Fin.cases bounded1148 (Fin.cases bounded1149 (Fin.cases bounded1150 (Fin.cases bounded1151 (Fin.cases bounded1152 (fun impossible => Fin.elim0 impossible))))))))))))))))))))))))))))))

private theorem bounded1122 : Bounded primes 10 4423 domain1122 := by
  apply bounded_cut (cut := 8419)
  · have checked : domain1122.all (fun n => decide (n ≤ 8419 ∨ 8419+10 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded1123
  · exact bounded1153

private theorem bounded1083 : Bounded primes 10 4423 domain1083 := by
  exact bounded_residues (p := 29) (by decide +kernel) (Fin.cases bounded1084 (Fin.cases bounded1085 (Fin.cases bounded1086 (Fin.cases bounded1087 (Fin.cases bounded1088 (Fin.cases bounded1089 (Fin.cases bounded1090 (Fin.cases bounded1091 (Fin.cases bounded1092 (Fin.cases bounded1093 (Fin.cases bounded1094 (Fin.cases bounded1095 (Fin.cases bounded1096 (Fin.cases bounded1097 (Fin.cases bounded1098 (Fin.cases bounded1099 (Fin.cases bounded1100 (Fin.cases bounded1101 (Fin.cases bounded1102 (Fin.cases bounded1103 (Fin.cases bounded1104 (Fin.cases bounded1105 (Fin.cases bounded1106 (Fin.cases bounded1107 (Fin.cases bounded1108 (Fin.cases bounded1109 (Fin.cases bounded1110 (Fin.cases bounded1111 (Fin.cases bounded1112 (fun impossible => Fin.elim0 impossible))))))))))))))))))))))))))))))

private theorem bounded1081 : Bounded primes 10 4423 domain1081 := by
  apply bounded_cut (cut := 4079)
  · have checked : domain1081.all (fun n => decide (n ≤ 4079 ∨ 4079+10 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded1082
  · exact bounded1083

private theorem bounded1066 : Bounded primes 10 4423 domain1066 := by
  exact bounded_residues (p := 37) (by decide +kernel) (Fin.cases bounded1067 (Fin.cases bounded1068 (Fin.cases bounded1069 (Fin.cases bounded1070 (Fin.cases bounded1071 (Fin.cases bounded1072 (Fin.cases bounded1073 (Fin.cases bounded1074 (Fin.cases bounded1075 (Fin.cases bounded1076 (Fin.cases bounded1077 (Fin.cases bounded1078 (Fin.cases bounded1079 (Fin.cases bounded1080 (Fin.cases bounded1081 (Fin.cases bounded1113 (Fin.cases bounded1114 (Fin.cases bounded1115 (Fin.cases bounded1116 (Fin.cases bounded1117 (Fin.cases bounded1118 (Fin.cases bounded1119 (Fin.cases bounded1120 (Fin.cases bounded1121 (Fin.cases bounded1122 (Fin.cases bounded1154 (Fin.cases bounded1155 (Fin.cases bounded1156 (Fin.cases bounded1157 (Fin.cases bounded1158 (Fin.cases bounded1159 (Fin.cases bounded1160 (Fin.cases bounded1161 (Fin.cases bounded1162 (Fin.cases bounded1163 (Fin.cases bounded1164 (Fin.cases bounded1165 (fun impossible => Fin.elim0 impossible))))))))))))))))))))))))))))))))))))))

private theorem bounded1065 : Bounded primes 10 4423 domain1065 := by
  apply bounded_cut (cut := 8594)
  · have checked : domain1065.all (fun n => decide (n ≤ 8594 ∨ 8594+10 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded1066
  · exact bounded1166

private theorem bounded1019 : Bounded primes 10 4423 domain1019 := by
  exact bounded_residues (p := 47) (by decide +kernel) (Fin.cases bounded1020 (Fin.cases bounded1021 (Fin.cases bounded1022 (Fin.cases bounded1023 (Fin.cases bounded1024 (Fin.cases bounded1025 (Fin.cases bounded1026 (Fin.cases bounded1027 (Fin.cases bounded1028 (Fin.cases bounded1029 (Fin.cases bounded1030 (Fin.cases bounded1031 (Fin.cases bounded1032 (Fin.cases bounded1033 (Fin.cases bounded1034 (Fin.cases bounded1035 (Fin.cases bounded1036 (Fin.cases bounded1037 (Fin.cases bounded1038 (Fin.cases bounded1039 (Fin.cases bounded1040 (Fin.cases bounded1041 (Fin.cases bounded1042 (Fin.cases bounded1043 (Fin.cases bounded1044 (Fin.cases bounded1045 (Fin.cases bounded1046 (Fin.cases bounded1047 (Fin.cases bounded1048 (Fin.cases bounded1049 (Fin.cases bounded1050 (Fin.cases bounded1051 (Fin.cases bounded1052 (Fin.cases bounded1053 (Fin.cases bounded1054 (Fin.cases bounded1055 (Fin.cases bounded1056 (Fin.cases bounded1057 (Fin.cases bounded1058 (Fin.cases bounded1059 (Fin.cases bounded1060 (Fin.cases bounded1061 (Fin.cases bounded1062 (Fin.cases bounded1063 (Fin.cases bounded1064 (Fin.cases bounded1065 (Fin.cases bounded1167 (fun impossible => Fin.elim0 impossible))))))))))))))))))))))))))))))))))))))))))))))))

private theorem bounded1018 : Bounded primes 10 4423 domain1018 := by
  apply bounded_cut (cut := 8909)
  · have checked : domain1018.all (fun n => decide (n ≤ 8909 ∨ 8909+10 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded1019
  · exact bounded1168

private theorem bounded1000 : Bounded primes 10 4423 domain1000 := by
  exact bounded_residues (p := 41) (by decide +kernel) (Fin.cases bounded1001 (Fin.cases bounded1002 (Fin.cases bounded1003 (Fin.cases bounded1004 (Fin.cases bounded1005 (Fin.cases bounded1006 (Fin.cases bounded1007 (Fin.cases bounded1008 (Fin.cases bounded1009 (Fin.cases bounded1010 (Fin.cases bounded1011 (Fin.cases bounded1012 (Fin.cases bounded1013 (Fin.cases bounded1014 (Fin.cases bounded1015 (Fin.cases bounded1016 (Fin.cases bounded1017 (Fin.cases bounded1018 (Fin.cases bounded1169 (Fin.cases bounded1170 (Fin.cases bounded1171 (Fin.cases bounded1172 (Fin.cases bounded1173 (Fin.cases bounded1174 (Fin.cases bounded1175 (Fin.cases bounded1176 (Fin.cases bounded1177 (Fin.cases bounded1178 (Fin.cases bounded1179 (Fin.cases bounded1180 (Fin.cases bounded1181 (Fin.cases bounded1182 (Fin.cases bounded1183 (Fin.cases bounded1184 (Fin.cases bounded1185 (Fin.cases bounded1186 (Fin.cases bounded1187 (Fin.cases bounded1188 (Fin.cases bounded1189 (Fin.cases bounded1190 (Fin.cases bounded1191 (fun impossible => Fin.elim0 impossible))))))))))))))))))))))))))))))))))))))))))

private theorem bounded999 : Bounded primes 10 4423 domain999 := by
  apply bounded_cut (cut := 9377)
  · have checked : domain999.all (fun n => decide (n ≤ 9377 ∨ 9377+10 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded1000
  · exact bounded1192

private theorem bounded978 : Bounded primes 10 4423 domain978 := by
  exact bounded_residues (p := 31) (by decide +kernel) (Fin.cases bounded979 (Fin.cases bounded980 (Fin.cases bounded981 (Fin.cases bounded982 (Fin.cases bounded983 (Fin.cases bounded984 (Fin.cases bounded985 (Fin.cases bounded986 (Fin.cases bounded987 (Fin.cases bounded988 (Fin.cases bounded989 (Fin.cases bounded990 (Fin.cases bounded991 (Fin.cases bounded992 (Fin.cases bounded993 (Fin.cases bounded994 (Fin.cases bounded995 (Fin.cases bounded996 (Fin.cases bounded997 (Fin.cases bounded998 (Fin.cases bounded999 (Fin.cases bounded1193 (Fin.cases bounded1194 (Fin.cases bounded1195 (Fin.cases bounded1196 (Fin.cases bounded1197 (Fin.cases bounded1198 (Fin.cases bounded1199 (Fin.cases bounded1200 (Fin.cases bounded1201 (Fin.cases bounded1202 (fun impossible => Fin.elim0 impossible))))))))))))))))))))))))))))))))

private theorem bounded977 : Bounded primes 10 4423 domain977 := by
  apply bounded_cut (cut := 9524)
  · have checked : domain977.all (fun n => decide (n ≤ 9524 ∨ 9524+10 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded978
  · exact bounded1203

private theorem bounded965 : Bounded primes 10 4423 domain965 := by
  exact bounded_residues (p := 23) (by decide +kernel) (Fin.cases bounded966 (Fin.cases bounded967 (Fin.cases bounded968 (Fin.cases bounded969 (Fin.cases bounded970 (Fin.cases bounded971 (Fin.cases bounded972 (Fin.cases bounded973 (Fin.cases bounded974 (Fin.cases bounded975 (Fin.cases bounded976 (Fin.cases bounded977 (Fin.cases bounded1204 (Fin.cases bounded1205 (Fin.cases bounded1206 (Fin.cases bounded1207 (Fin.cases bounded1208 (Fin.cases bounded1209 (Fin.cases bounded1210 (Fin.cases bounded1211 (Fin.cases bounded1212 (Fin.cases bounded1213 (Fin.cases bounded1214 (fun impossible => Fin.elim0 impossible))))))))))))))))))))))))

private theorem bounded963 : Bounded primes 10 4423 domain963 := by
  apply bounded_cut (cut := 3947)
  · have checked : domain963.all (fun n => decide (n ≤ 3947 ∨ 3947+10 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded964
  · exact bounded965

private theorem bounded961 : Bounded primes 10 4423 domain961 := by
  exact bounded_residues (p := 19) (by decide +kernel) (Fin.cases bounded962 (Fin.cases bounded963 (Fin.cases bounded1215 (Fin.cases bounded1216 (Fin.cases bounded1217 (Fin.cases bounded1218 (Fin.cases bounded1219 (Fin.cases bounded1220 (Fin.cases bounded1221 (Fin.cases bounded1222 (Fin.cases bounded1318 (Fin.cases bounded1319 (Fin.cases bounded1320 (Fin.cases bounded1346 (Fin.cases bounded1347 (Fin.cases bounded1348 (Fin.cases bounded1349 (Fin.cases bounded1350 (Fin.cases bounded1351 (fun impossible => Fin.elim0 impossible))))))))))))))))))))

private theorem bounded960 : Bounded primes 10 4423 domain960 := by
  apply bounded_cut (cut := 9917)
  · have checked : domain960.all (fun n => decide (n ≤ 9917 ∨ 9917+10 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded961
  · exact bounded1352

private theorem bounded958 : Bounded primes 10 4423 domain958 := by
  apply bounded_cut (cut := 2944)
  · have checked : domain958.all (fun n => decide (n ≤ 2944 ∨ 2944+10 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded959
  · exact bounded960

private theorem bounded896 : Bounded primes 10 4423 domain896 := by
  exact bounded_residues (p := 31) (by decide +kernel) (Fin.cases bounded897 (Fin.cases bounded898 (Fin.cases bounded899 (Fin.cases bounded900 (Fin.cases bounded901 (Fin.cases bounded902 (Fin.cases bounded903 (Fin.cases bounded904 (Fin.cases bounded905 (Fin.cases bounded906 (Fin.cases bounded907 (Fin.cases bounded908 (Fin.cases bounded909 (Fin.cases bounded910 (Fin.cases bounded911 (Fin.cases bounded912 (Fin.cases bounded913 (Fin.cases bounded914 (Fin.cases bounded915 (Fin.cases bounded916 (Fin.cases bounded917 (Fin.cases bounded918 (Fin.cases bounded919 (Fin.cases bounded920 (Fin.cases bounded921 (Fin.cases bounded922 (Fin.cases bounded923 (Fin.cases bounded924 (Fin.cases bounded925 (Fin.cases bounded926 (Fin.cases bounded927 (fun impossible => Fin.elim0 impossible))))))))))))))))))))))))))))))))

private theorem bounded868 : Bounded primes 10 4423 domain868 := by
  exact bounded_residues (p := 37) (by decide +kernel) (Fin.cases bounded869 (Fin.cases bounded870 (Fin.cases bounded871 (Fin.cases bounded872 (Fin.cases bounded873 (Fin.cases bounded874 (Fin.cases bounded875 (Fin.cases bounded876 (Fin.cases bounded877 (Fin.cases bounded878 (Fin.cases bounded879 (Fin.cases bounded880 (Fin.cases bounded881 (Fin.cases bounded882 (Fin.cases bounded883 (Fin.cases bounded884 (Fin.cases bounded885 (Fin.cases bounded886 (Fin.cases bounded887 (Fin.cases bounded888 (Fin.cases bounded889 (Fin.cases bounded890 (Fin.cases bounded891 (Fin.cases bounded892 (Fin.cases bounded893 (Fin.cases bounded894 (Fin.cases bounded895 (Fin.cases bounded896 (Fin.cases bounded928 (Fin.cases bounded929 (Fin.cases bounded930 (Fin.cases bounded931 (Fin.cases bounded932 (Fin.cases bounded933 (Fin.cases bounded934 (Fin.cases bounded935 (Fin.cases bounded936 (fun impossible => Fin.elim0 impossible))))))))))))))))))))))))))))))))))))))

private theorem bounded859 : Bounded primes 10 4423 domain859 := by
  exact bounded_residues (p := 23) (by decide +kernel) (Fin.cases bounded860 (Fin.cases bounded861 (Fin.cases bounded862 (Fin.cases bounded863 (Fin.cases bounded864 (Fin.cases bounded865 (Fin.cases bounded866 (Fin.cases bounded867 (Fin.cases bounded868 (Fin.cases bounded937 (Fin.cases bounded938 (Fin.cases bounded939 (Fin.cases bounded940 (Fin.cases bounded941 (Fin.cases bounded942 (Fin.cases bounded943 (Fin.cases bounded944 (Fin.cases bounded945 (Fin.cases bounded946 (Fin.cases bounded947 (Fin.cases bounded948 (Fin.cases bounded949 (Fin.cases bounded950 (fun impossible => Fin.elim0 impossible))))))))))))))))))))))))

private theorem bounded858 : Bounded primes 10 4423 domain858 := by
  apply bounded_cut (cut := 10799)
  · have checked : domain858.all (fun n => decide (n ≤ 10799 ∨ 10799+10 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded859
  · exact bounded951

private theorem bounded856 : Bounded primes 10 4423 domain856 := by
  apply bounded_cut (cut := 6242)
  · have checked : domain856.all (fun n => decide (n ≤ 6242 ∨ 6242+10 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded857
  · exact bounded858

private theorem bounded829 : Bounded primes 10 4423 domain829 := by
  exact bounded_residues (p := 23) (by decide +kernel) (Fin.cases bounded830 (Fin.cases bounded831 (Fin.cases bounded832 (Fin.cases bounded833 (Fin.cases bounded834 (Fin.cases bounded835 (Fin.cases bounded836 (Fin.cases bounded837 (Fin.cases bounded838 (Fin.cases bounded839 (Fin.cases bounded840 (Fin.cases bounded841 (Fin.cases bounded842 (Fin.cases bounded843 (Fin.cases bounded844 (Fin.cases bounded845 (Fin.cases bounded846 (Fin.cases bounded847 (Fin.cases bounded848 (Fin.cases bounded849 (Fin.cases bounded850 (Fin.cases bounded851 (Fin.cases bounded852 (fun impossible => Fin.elim0 impossible))))))))))))))))))))))))

private theorem bounded828 : Bounded primes 10 4423 domain828 := by
  apply bounded_cut (cut := 11597)
  · have checked : domain828.all (fun n => decide (n ≤ 11597 ∨ 11597+10 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded829
  · exact bounded853

private theorem bounded718 : Bounded primes 10 4423 domain718 := by
  exact bounded_residues (p := 29) (by decide +kernel) (Fin.cases bounded719 (Fin.cases bounded720 (Fin.cases bounded721 (Fin.cases bounded722 (Fin.cases bounded723 (Fin.cases bounded724 (Fin.cases bounded725 (Fin.cases bounded726 (Fin.cases bounded727 (Fin.cases bounded728 (Fin.cases bounded729 (Fin.cases bounded730 (Fin.cases bounded731 (Fin.cases bounded732 (Fin.cases bounded733 (Fin.cases bounded734 (Fin.cases bounded735 (Fin.cases bounded736 (Fin.cases bounded737 (Fin.cases bounded738 (Fin.cases bounded739 (Fin.cases bounded740 (Fin.cases bounded741 (Fin.cases bounded742 (Fin.cases bounded743 (Fin.cases bounded744 (Fin.cases bounded745 (Fin.cases bounded746 (Fin.cases bounded747 (fun impossible => Fin.elim0 impossible))))))))))))))))))))))))))))))

private theorem bounded717 : Bounded primes 10 4423 domain717 := by
  apply bounded_cut (cut := 10924)
  · have checked : domain717.all (fun n => decide (n ≤ 10924 ∨ 10924+10 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded718
  · exact bounded748

private theorem bounded678 : Bounded primes 10 4423 domain678 := by
  exact bounded_residues (p := 29) (by decide +kernel) (Fin.cases bounded679 (Fin.cases bounded680 (Fin.cases bounded681 (Fin.cases bounded682 (Fin.cases bounded683 (Fin.cases bounded684 (Fin.cases bounded685 (Fin.cases bounded686 (Fin.cases bounded687 (Fin.cases bounded688 (Fin.cases bounded689 (Fin.cases bounded690 (Fin.cases bounded691 (Fin.cases bounded692 (Fin.cases bounded693 (Fin.cases bounded694 (Fin.cases bounded695 (Fin.cases bounded696 (Fin.cases bounded697 (Fin.cases bounded698 (Fin.cases bounded699 (Fin.cases bounded700 (Fin.cases bounded701 (Fin.cases bounded702 (Fin.cases bounded703 (Fin.cases bounded704 (Fin.cases bounded705 (Fin.cases bounded706 (Fin.cases bounded707 (fun impossible => Fin.elim0 impossible))))))))))))))))))))))))))))))

private theorem bounded676 : Bounded primes 10 4423 domain676 := by
  apply bounded_cut (cut := 6584)
  · have checked : domain676.all (fun n => decide (n ≤ 6584 ∨ 6584+10 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded677
  · exact bounded678

private theorem bounded669 : Bounded primes 10 4423 domain669 := by
  exact bounded_residues (p := 37) (by decide +kernel) (Fin.cases bounded670 (Fin.cases bounded671 (Fin.cases bounded672 (Fin.cases bounded673 (Fin.cases bounded674 (Fin.cases bounded675 (Fin.cases bounded676 (Fin.cases bounded708 (Fin.cases bounded709 (Fin.cases bounded710 (Fin.cases bounded711 (Fin.cases bounded712 (Fin.cases bounded713 (Fin.cases bounded714 (Fin.cases bounded715 (Fin.cases bounded716 (Fin.cases bounded717 (Fin.cases bounded749 (Fin.cases bounded750 (Fin.cases bounded751 (Fin.cases bounded752 (Fin.cases bounded753 (Fin.cases bounded754 (Fin.cases bounded755 (Fin.cases bounded756 (Fin.cases bounded757 (Fin.cases bounded758 (Fin.cases bounded759 (Fin.cases bounded760 (Fin.cases bounded761 (Fin.cases bounded762 (Fin.cases bounded763 (Fin.cases bounded764 (Fin.cases bounded765 (Fin.cases bounded766 (Fin.cases bounded767 (Fin.cases bounded768 (fun impossible => Fin.elim0 impossible))))))))))))))))))))))))))))))))))))))

private theorem bounded667 : Bounded primes 10 4423 domain667 := by
  apply bounded_cut (cut := 6406)
  · have checked : domain667.all (fun n => decide (n ≤ 6406 ∨ 6406+10 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded668
  · exact bounded669

private theorem bounded642 : Bounded primes 10 4423 domain642 := by
  exact bounded_residues (p := 47) (by decide +kernel) (Fin.cases bounded643 (Fin.cases bounded644 (Fin.cases bounded645 (Fin.cases bounded646 (Fin.cases bounded647 (Fin.cases bounded648 (Fin.cases bounded649 (Fin.cases bounded650 (Fin.cases bounded651 (Fin.cases bounded652 (Fin.cases bounded653 (Fin.cases bounded654 (Fin.cases bounded655 (Fin.cases bounded656 (Fin.cases bounded657 (Fin.cases bounded658 (Fin.cases bounded659 (Fin.cases bounded660 (Fin.cases bounded661 (Fin.cases bounded662 (Fin.cases bounded663 (Fin.cases bounded664 (Fin.cases bounded665 (Fin.cases bounded666 (Fin.cases bounded667 (Fin.cases bounded769 (Fin.cases bounded770 (Fin.cases bounded771 (Fin.cases bounded772 (Fin.cases bounded773 (Fin.cases bounded774 (Fin.cases bounded775 (Fin.cases bounded776 (Fin.cases bounded777 (Fin.cases bounded778 (Fin.cases bounded779 (Fin.cases bounded780 (Fin.cases bounded781 (Fin.cases bounded782 (Fin.cases bounded783 (Fin.cases bounded784 (Fin.cases bounded785 (Fin.cases bounded786 (Fin.cases bounded787 (Fin.cases bounded788 (Fin.cases bounded789 (Fin.cases bounded790 (fun impossible => Fin.elim0 impossible))))))))))))))))))))))))))))))))))))))))))))))))

private theorem bounded640 : Bounded primes 10 4423 domain640 := by
  apply bounded_cut (cut := 6092)
  · have checked : domain640.all (fun n => decide (n ≤ 6092 ∨ 6092+10 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded641
  · exact bounded642

private theorem bounded606 : Bounded primes 10 4423 domain606 := by
  exact bounded_residues (p := 41) (by decide +kernel) (Fin.cases bounded607 (Fin.cases bounded608 (Fin.cases bounded609 (Fin.cases bounded610 (Fin.cases bounded611 (Fin.cases bounded612 (Fin.cases bounded613 (Fin.cases bounded614 (Fin.cases bounded615 (Fin.cases bounded616 (Fin.cases bounded617 (Fin.cases bounded618 (Fin.cases bounded619 (Fin.cases bounded620 (Fin.cases bounded621 (Fin.cases bounded622 (Fin.cases bounded623 (Fin.cases bounded624 (Fin.cases bounded625 (Fin.cases bounded626 (Fin.cases bounded627 (Fin.cases bounded628 (Fin.cases bounded629 (Fin.cases bounded630 (Fin.cases bounded631 (Fin.cases bounded632 (Fin.cases bounded633 (Fin.cases bounded634 (Fin.cases bounded635 (Fin.cases bounded636 (Fin.cases bounded637 (Fin.cases bounded638 (Fin.cases bounded639 (Fin.cases bounded640 (Fin.cases bounded791 (Fin.cases bounded792 (Fin.cases bounded793 (Fin.cases bounded794 (Fin.cases bounded795 (Fin.cases bounded796 (Fin.cases bounded797 (fun impossible => Fin.elim0 impossible))))))))))))))))))))))))))))))))))))))))))

private theorem bounded604 : Bounded primes 10 4423 domain604 := by
  apply bounded_cut (cut := 5627)
  · have checked : domain604.all (fun n => decide (n ≤ 5627 ∨ 5627+10 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded605
  · exact bounded606

private theorem bounded581 : Bounded primes 10 4423 domain581 := by
  exact bounded_residues (p := 31) (by decide +kernel) (Fin.cases bounded582 (Fin.cases bounded583 (Fin.cases bounded584 (Fin.cases bounded585 (Fin.cases bounded586 (Fin.cases bounded587 (Fin.cases bounded588 (Fin.cases bounded589 (Fin.cases bounded590 (Fin.cases bounded591 (Fin.cases bounded592 (Fin.cases bounded593 (Fin.cases bounded594 (Fin.cases bounded595 (Fin.cases bounded596 (Fin.cases bounded597 (Fin.cases bounded598 (Fin.cases bounded599 (Fin.cases bounded600 (Fin.cases bounded601 (Fin.cases bounded602 (Fin.cases bounded603 (Fin.cases bounded604 (Fin.cases bounded798 (Fin.cases bounded799 (Fin.cases bounded800 (Fin.cases bounded801 (Fin.cases bounded802 (Fin.cases bounded803 (Fin.cases bounded804 (Fin.cases bounded805 (fun impossible => Fin.elim0 impossible))))))))))))))))))))))))))))))))

private theorem bounded579 : Bounded primes 10 4423 domain579 := by
  apply bounded_cut (cut := 5479)
  · have checked : domain579.all (fun n => decide (n ≤ 5479 ∨ 5479+10 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded580
  · exact bounded581

private theorem bounded570 : Bounded primes 10 4423 domain570 := by
  exact bounded_residues (p := 23) (by decide +kernel) (Fin.cases bounded571 (Fin.cases bounded572 (Fin.cases bounded573 (Fin.cases bounded574 (Fin.cases bounded575 (Fin.cases bounded576 (Fin.cases bounded577 (Fin.cases bounded578 (Fin.cases bounded579 (Fin.cases bounded806 (Fin.cases bounded807 (Fin.cases bounded808 (Fin.cases bounded809 (Fin.cases bounded810 (Fin.cases bounded811 (Fin.cases bounded812 (Fin.cases bounded813 (Fin.cases bounded814 (Fin.cases bounded815 (Fin.cases bounded816 (Fin.cases bounded817 (Fin.cases bounded818 (Fin.cases bounded819 (fun impossible => Fin.elim0 impossible))))))))))))))))))))))))

private theorem bounded569 : Bounded primes 10 4423 domain569 := by
  apply bounded_cut (cut := 11057)
  · have checked : domain569.all (fun n => decide (n ≤ 11057 ∨ 11057+10 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded570
  · exact bounded820

private theorem bounded564 : Bounded primes 10 4423 domain564 := by
  exact bounded_residues (p := 19) (by decide +kernel) (Fin.cases bounded565 (Fin.cases bounded566 (Fin.cases bounded567 (Fin.cases bounded568 (Fin.cases bounded569 (Fin.cases bounded821 (Fin.cases bounded822 (Fin.cases bounded823 (Fin.cases bounded824 (Fin.cases bounded825 (Fin.cases bounded826 (Fin.cases bounded827 (Fin.cases bounded828 (Fin.cases bounded854 (Fin.cases bounded855 (Fin.cases bounded856 (Fin.cases bounded952 (Fin.cases bounded953 (Fin.cases bounded954 (fun impossible => Fin.elim0 impossible))))))))))))))))))))

private theorem bounded563 : Bounded primes 10 4423 domain563 := by
  apply bounded_cut (cut := 12059)
  · have checked : domain563.all (fun n => decide (n ≤ 12059 ∨ 12059+10 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded564
  · exact bounded955

private theorem bounded561 : Bounded primes 10 4423 domain561 := by
  apply bounded_cut (cut := 5087)
  · have checked : domain561.all (fun n => decide (n ≤ 5087 ∨ 5087+10 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded562
  · exact bounded563

private theorem bounded510 : Bounded primes 10 4423 domain510 := by
  exact bounded_residues (p := 31) (by decide +kernel) (Fin.cases bounded511 (Fin.cases bounded512 (Fin.cases bounded513 (Fin.cases bounded514 (Fin.cases bounded515 (Fin.cases bounded516 (Fin.cases bounded517 (Fin.cases bounded518 (Fin.cases bounded519 (Fin.cases bounded520 (Fin.cases bounded521 (Fin.cases bounded522 (Fin.cases bounded523 (Fin.cases bounded524 (Fin.cases bounded525 (Fin.cases bounded526 (Fin.cases bounded527 (Fin.cases bounded528 (Fin.cases bounded529 (Fin.cases bounded530 (Fin.cases bounded531 (Fin.cases bounded532 (Fin.cases bounded533 (Fin.cases bounded534 (Fin.cases bounded535 (Fin.cases bounded536 (Fin.cases bounded537 (Fin.cases bounded538 (Fin.cases bounded539 (Fin.cases bounded540 (Fin.cases bounded541 (fun impossible => Fin.elim0 impossible))))))))))))))))))))))))))))))))

private theorem bounded487 : Bounded primes 10 4423 domain487 := by
  exact bounded_residues (p := 23) (by decide +kernel) (Fin.cases bounded488 (Fin.cases bounded489 (Fin.cases bounded490 (Fin.cases bounded491 (Fin.cases bounded492 (Fin.cases bounded493 (Fin.cases bounded494 (Fin.cases bounded495 (Fin.cases bounded496 (Fin.cases bounded497 (Fin.cases bounded498 (Fin.cases bounded499 (Fin.cases bounded500 (Fin.cases bounded501 (Fin.cases bounded502 (Fin.cases bounded503 (Fin.cases bounded504 (Fin.cases bounded505 (Fin.cases bounded506 (Fin.cases bounded507 (Fin.cases bounded508 (Fin.cases bounded509 (Fin.cases bounded510 (fun impossible => Fin.elim0 impossible))))))))))))))))))))))))

private theorem bounded486 : Bounded primes 10 4423 domain486 := by
  exact bounded_residues (p := 19) (by decide +kernel) (Fin.cases bounded487 (Fin.cases bounded542 (Fin.cases bounded543 (Fin.cases bounded544 (Fin.cases bounded545 (Fin.cases bounded546 (Fin.cases bounded547 (Fin.cases bounded548 (Fin.cases bounded549 (Fin.cases bounded550 (Fin.cases bounded551 (Fin.cases bounded552 (Fin.cases bounded553 (Fin.cases bounded554 (Fin.cases bounded555 (Fin.cases bounded556 (Fin.cases bounded557 (Fin.cases bounded558 (Fin.cases bounded559 (fun impossible => Fin.elim0 impossible))))))))))))))))))))

private theorem bounded484 : Bounded primes 10 4423 domain484 := by
  apply bounded_cut (cut := 7396)
  · have checked : domain484.all (fun n => decide (n ≤ 7396 ∨ 7396+10 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded485
  · exact bounded486

private theorem bounded423 : Bounded primes 10 4423 domain423 := by
  exact bounded_residues (p := 41) (by decide +kernel) (Fin.cases bounded424 (Fin.cases bounded425 (Fin.cases bounded426 (Fin.cases bounded427 (Fin.cases bounded428 (Fin.cases bounded429 (Fin.cases bounded430 (Fin.cases bounded431 (Fin.cases bounded432 (Fin.cases bounded433 (Fin.cases bounded434 (Fin.cases bounded435 (Fin.cases bounded436 (Fin.cases bounded437 (Fin.cases bounded438 (Fin.cases bounded439 (Fin.cases bounded440 (Fin.cases bounded441 (Fin.cases bounded442 (Fin.cases bounded443 (Fin.cases bounded444 (Fin.cases bounded445 (Fin.cases bounded446 (Fin.cases bounded447 (Fin.cases bounded448 (Fin.cases bounded449 (Fin.cases bounded450 (Fin.cases bounded451 (Fin.cases bounded452 (Fin.cases bounded453 (Fin.cases bounded454 (Fin.cases bounded455 (Fin.cases bounded456 (Fin.cases bounded457 (Fin.cases bounded458 (Fin.cases bounded459 (Fin.cases bounded460 (Fin.cases bounded461 (Fin.cases bounded462 (Fin.cases bounded463 (Fin.cases bounded464 (fun impossible => Fin.elim0 impossible))))))))))))))))))))))))))))))))))))))))))

private theorem bounded421 : Bounded primes 10 4423 domain421 := by
  apply bounded_cut (cut := 3092)
  · have checked : domain421.all (fun n => decide (n ≤ 3092 ∨ 3092+10 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded422
  · exact bounded423

private theorem bounded405 : Bounded primes 10 4423 domain405 := by
  exact bounded_residues (p := 23) (by decide +kernel) (Fin.cases bounded406 (Fin.cases bounded407 (Fin.cases bounded408 (Fin.cases bounded409 (Fin.cases bounded410 (Fin.cases bounded411 (Fin.cases bounded412 (Fin.cases bounded413 (Fin.cases bounded414 (Fin.cases bounded415 (Fin.cases bounded416 (Fin.cases bounded417 (Fin.cases bounded418 (Fin.cases bounded419 (Fin.cases bounded420 (Fin.cases bounded421 (Fin.cases bounded465 (Fin.cases bounded466 (Fin.cases bounded467 (Fin.cases bounded468 (Fin.cases bounded469 (Fin.cases bounded470 (Fin.cases bounded471 (fun impossible => Fin.elim0 impossible))))))))))))))))))))))))

private theorem bounded404 : Bounded primes 10 4423 domain404 := by
  apply bounded_cut (cut := 8401)
  · have checked : domain404.all (fun n => decide (n ≤ 8401 ∨ 8401+10 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded405
  · exact bounded472

private theorem bounded402 : Bounded primes 10 4423 domain402 := by
  apply bounded_cut (cut := 2987)
  · have checked : domain402.all (fun n => decide (n ≤ 2987 ∨ 2987+10 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded403
  · exact bounded404

private theorem bounded362 : Bounded primes 10 4423 domain362 := by
  exact bounded_residues (p := 29) (by decide +kernel) (Fin.cases bounded363 (Fin.cases bounded364 (Fin.cases bounded365 (Fin.cases bounded366 (Fin.cases bounded367 (Fin.cases bounded368 (Fin.cases bounded369 (Fin.cases bounded370 (Fin.cases bounded371 (Fin.cases bounded372 (Fin.cases bounded373 (Fin.cases bounded374 (Fin.cases bounded375 (Fin.cases bounded376 (Fin.cases bounded377 (Fin.cases bounded378 (Fin.cases bounded379 (Fin.cases bounded380 (Fin.cases bounded381 (Fin.cases bounded382 (Fin.cases bounded383 (Fin.cases bounded384 (Fin.cases bounded385 (Fin.cases bounded386 (Fin.cases bounded387 (Fin.cases bounded388 (Fin.cases bounded389 (Fin.cases bounded390 (Fin.cases bounded391 (fun impossible => Fin.elim0 impossible))))))))))))))))))))))))))))))

private theorem bounded360 : Bounded primes 10 4423 domain360 := by
  apply bounded_cut (cut := 4519)
  · have checked : domain360.all (fun n => decide (n ≤ 4519 ∨ 4519+10 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded361
  · exact bounded362

private theorem bounded344 : Bounded primes 10 4423 domain344 := by
  exact bounded_residues (p := 23) (by decide +kernel) (Fin.cases bounded345 (Fin.cases bounded346 (Fin.cases bounded347 (Fin.cases bounded348 (Fin.cases bounded349 (Fin.cases bounded350 (Fin.cases bounded351 (Fin.cases bounded352 (Fin.cases bounded353 (Fin.cases bounded354 (Fin.cases bounded355 (Fin.cases bounded356 (Fin.cases bounded357 (Fin.cases bounded358 (Fin.cases bounded359 (Fin.cases bounded360 (Fin.cases bounded392 (Fin.cases bounded393 (Fin.cases bounded394 (Fin.cases bounded395 (Fin.cases bounded396 (Fin.cases bounded397 (Fin.cases bounded398 (fun impossible => Fin.elim0 impossible))))))))))))))))))))))))

private theorem bounded342 : Bounded primes 10 4423 domain342 := by
  apply bounded_cut (cut := 4142)
  · have checked : domain342.all (fun n => decide (n ≤ 4142 ∨ 4142+10 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded343
  · exact bounded344

private theorem bounded335 : Bounded primes 10 4423 domain335 := by
  exact bounded_residues (p := 19) (by decide +kernel) (Fin.cases bounded336 (Fin.cases bounded337 (Fin.cases bounded338 (Fin.cases bounded339 (Fin.cases bounded340 (Fin.cases bounded341 (Fin.cases bounded342 (Fin.cases bounded399 (Fin.cases bounded400 (Fin.cases bounded401 (Fin.cases bounded402 (Fin.cases bounded473 (Fin.cases bounded474 (Fin.cases bounded475 (Fin.cases bounded476 (Fin.cases bounded477 (Fin.cases bounded478 (Fin.cases bounded479 (Fin.cases bounded480 (fun impossible => Fin.elim0 impossible))))))))))))))))))))

private theorem bounded334 : Bounded primes 10 4423 domain334 := by
  apply bounded_cut (cut := 10382)
  · have checked : domain334.all (fun n => decide (n ≤ 10382 ∨ 10382+10 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded335
  · exact bounded481

private theorem bounded313 : Bounded primes 10 4423 domain313 := by
  exact bounded_residues (p := 19) (by decide +kernel) (Fin.cases bounded314 (Fin.cases bounded315 (Fin.cases bounded316 (Fin.cases bounded317 (Fin.cases bounded318 (Fin.cases bounded319 (Fin.cases bounded320 (Fin.cases bounded321 (Fin.cases bounded322 (Fin.cases bounded323 (Fin.cases bounded324 (Fin.cases bounded325 (Fin.cases bounded326 (Fin.cases bounded327 (Fin.cases bounded328 (Fin.cases bounded329 (Fin.cases bounded330 (Fin.cases bounded331 (Fin.cases bounded332 (fun impossible => Fin.elim0 impossible))))))))))))))))))))

private theorem bounded312 : Bounded primes 10 4423 domain312 := by
  apply bounded_cut (cut := 9602)
  · have checked : domain312.all (fun n => decide (n ≤ 9602 ∨ 9602+10 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded313
  · exact bounded333

private theorem bounded310 : Bounded primes 10 4423 domain310 := by
  apply bounded_cut (cut := 2942)
  · have checked : domain310.all (fun n => decide (n ≤ 2942 ∨ 2942+10 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded311
  · exact bounded312

private theorem bounded256 : Bounded primes 10 4423 domain256 := by
  exact bounded_residues (p := 31) (by decide +kernel) (Fin.cases bounded257 (Fin.cases bounded258 (Fin.cases bounded259 (Fin.cases bounded260 (Fin.cases bounded261 (Fin.cases bounded262 (Fin.cases bounded263 (Fin.cases bounded264 (Fin.cases bounded265 (Fin.cases bounded266 (Fin.cases bounded267 (Fin.cases bounded268 (Fin.cases bounded269 (Fin.cases bounded270 (Fin.cases bounded271 (Fin.cases bounded272 (Fin.cases bounded273 (Fin.cases bounded274 (Fin.cases bounded275 (Fin.cases bounded276 (Fin.cases bounded277 (Fin.cases bounded278 (Fin.cases bounded279 (Fin.cases bounded280 (Fin.cases bounded281 (Fin.cases bounded282 (Fin.cases bounded283 (Fin.cases bounded284 (Fin.cases bounded285 (Fin.cases bounded286 (Fin.cases bounded287 (fun impossible => Fin.elim0 impossible))))))))))))))))))))))))))))))))

private theorem bounded255 : Bounded primes 10 4423 domain255 := by
  apply bounded_cut (cut := 7922)
  · have checked : domain255.all (fun n => decide (n ≤ 7922 ∨ 7922+10 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded256
  · exact bounded288

private theorem bounded239 : Bounded primes 10 4423 domain239 := by
  exact bounded_residues (p := 23) (by decide +kernel) (Fin.cases bounded240 (Fin.cases bounded241 (Fin.cases bounded242 (Fin.cases bounded243 (Fin.cases bounded244 (Fin.cases bounded245 (Fin.cases bounded246 (Fin.cases bounded247 (Fin.cases bounded248 (Fin.cases bounded249 (Fin.cases bounded250 (Fin.cases bounded251 (Fin.cases bounded252 (Fin.cases bounded253 (Fin.cases bounded254 (Fin.cases bounded255 (Fin.cases bounded289 (Fin.cases bounded290 (Fin.cases bounded291 (Fin.cases bounded292 (Fin.cases bounded293 (Fin.cases bounded294 (Fin.cases bounded295 (fun impossible => Fin.elim0 impossible))))))))))))))))))))))))

private theorem bounded238 : Bounded primes 10 4423 domain238 := by
  apply bounded_cut (cut := 8132)
  · have checked : domain238.all (fun n => decide (n ≤ 8132 ∨ 8132+10 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded239
  · exact bounded296

private theorem bounded184 : Bounded primes 10 4423 domain184 := by
  exact bounded_residues (p := 31) (by decide +kernel) (Fin.cases bounded185 (Fin.cases bounded186 (Fin.cases bounded187 (Fin.cases bounded188 (Fin.cases bounded189 (Fin.cases bounded190 (Fin.cases bounded191 (Fin.cases bounded192 (Fin.cases bounded193 (Fin.cases bounded194 (Fin.cases bounded195 (Fin.cases bounded196 (Fin.cases bounded197 (Fin.cases bounded198 (Fin.cases bounded199 (Fin.cases bounded200 (Fin.cases bounded201 (Fin.cases bounded202 (Fin.cases bounded203 (Fin.cases bounded204 (Fin.cases bounded205 (Fin.cases bounded206 (Fin.cases bounded207 (Fin.cases bounded208 (Fin.cases bounded209 (Fin.cases bounded210 (Fin.cases bounded211 (Fin.cases bounded212 (Fin.cases bounded213 (Fin.cases bounded214 (Fin.cases bounded215 (fun impossible => Fin.elim0 impossible))))))))))))))))))))))))))))))))

private theorem bounded182 : Bounded primes 10 4423 domain182 := by
  apply bounded_cut (cut := 7082)
  · have checked : domain182.all (fun n => decide (n ≤ 7082 ∨ 7082+10 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded183
  · exact bounded184

private theorem bounded177 : Bounded primes 10 4423 domain177 := by
  exact bounded_residues (p := 23) (by decide +kernel) (Fin.cases bounded178 (Fin.cases bounded179 (Fin.cases bounded180 (Fin.cases bounded181 (Fin.cases bounded182 (Fin.cases bounded216 (Fin.cases bounded217 (Fin.cases bounded218 (Fin.cases bounded219 (Fin.cases bounded220 (Fin.cases bounded221 (Fin.cases bounded222 (Fin.cases bounded223 (Fin.cases bounded224 (Fin.cases bounded225 (Fin.cases bounded226 (Fin.cases bounded227 (Fin.cases bounded228 (Fin.cases bounded229 (Fin.cases bounded230 (Fin.cases bounded231 (Fin.cases bounded232 (Fin.cases bounded233 (fun impossible => Fin.elim0 impossible))))))))))))))))))))))))

private theorem bounded175 : Bounded primes 10 4423 domain175 := by
  apply bounded_cut (cut := 6872)
  · have checked : domain175.all (fun n => decide (n ≤ 6872 ∨ 6872+10 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded176
  · exact bounded177

private theorem bounded174 : Bounded primes 10 4423 domain174 := by
  exact bounded_residues (p := 19) (by decide +kernel) (Fin.cases bounded175 (Fin.cases bounded234 (Fin.cases bounded235 (Fin.cases bounded236 (Fin.cases bounded237 (Fin.cases bounded238 (Fin.cases bounded297 (Fin.cases bounded298 (Fin.cases bounded299 (Fin.cases bounded300 (Fin.cases bounded301 (Fin.cases bounded302 (Fin.cases bounded303 (Fin.cases bounded304 (Fin.cases bounded305 (Fin.cases bounded306 (Fin.cases bounded307 (Fin.cases bounded308 (Fin.cases bounded309 (fun impossible => Fin.elim0 impossible))))))))))))))))))))

private theorem bounded153 : Bounded primes 10 4423 domain153 := by
  exact bounded_residues (p := 19) (by decide +kernel) (Fin.cases bounded154 (Fin.cases bounded155 (Fin.cases bounded156 (Fin.cases bounded157 (Fin.cases bounded158 (Fin.cases bounded159 (Fin.cases bounded160 (Fin.cases bounded161 (Fin.cases bounded162 (Fin.cases bounded163 (Fin.cases bounded164 (Fin.cases bounded165 (Fin.cases bounded166 (Fin.cases bounded167 (Fin.cases bounded168 (Fin.cases bounded169 (Fin.cases bounded170 (Fin.cases bounded171 (Fin.cases bounded172 (fun impossible => Fin.elim0 impossible))))))))))))))))))))

private theorem bounded152 : Bounded primes 10 4423 domain152 := by
  apply bounded_cut (cut := 12062)
  · have checked : domain152.all (fun n => decide (n ≤ 12062 ∨ 12062+10 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded153
  · exact bounded173

private theorem bounded150 : Bounded primes 10 4423 domain150 := by
  apply bounded_cut (cut := 5402)
  · have checked : domain150.all (fun n => decide (n ≤ 5402 ∨ 5402+10 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded151
  · exact bounded152

private theorem bounded100 : Bounded primes 10 4423 domain100 := by
  exact bounded_residues (p := 29) (by decide +kernel) (Fin.cases bounded101 (Fin.cases bounded102 (Fin.cases bounded103 (Fin.cases bounded104 (Fin.cases bounded105 (Fin.cases bounded106 (Fin.cases bounded107 (Fin.cases bounded108 (Fin.cases bounded109 (Fin.cases bounded110 (Fin.cases bounded111 (Fin.cases bounded112 (Fin.cases bounded113 (Fin.cases bounded114 (Fin.cases bounded115 (Fin.cases bounded116 (Fin.cases bounded117 (Fin.cases bounded118 (Fin.cases bounded119 (Fin.cases bounded120 (Fin.cases bounded121 (Fin.cases bounded122 (Fin.cases bounded123 (Fin.cases bounded124 (Fin.cases bounded125 (Fin.cases bounded126 (Fin.cases bounded127 (Fin.cases bounded128 (Fin.cases bounded129 (fun impossible => Fin.elim0 impossible))))))))))))))))))))))))))))))

private theorem bounded99 : Bounded primes 10 4423 domain99 := by
  apply bounded_cut (cut := 10484)
  · have checked : domain99.all (fun n => decide (n ≤ 10484 ∨ 10484+10 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded100
  · exact bounded130

private theorem bounded94 : Bounded primes 10 4423 domain94 := by
  exact bounded_residues (p := 23) (by decide +kernel) (Fin.cases bounded95 (Fin.cases bounded96 (Fin.cases bounded97 (Fin.cases bounded98 (Fin.cases bounded99 (Fin.cases bounded131 (Fin.cases bounded132 (Fin.cases bounded133 (Fin.cases bounded134 (Fin.cases bounded135 (Fin.cases bounded136 (Fin.cases bounded137 (Fin.cases bounded138 (Fin.cases bounded139 (Fin.cases bounded140 (Fin.cases bounded141 (Fin.cases bounded142 (Fin.cases bounded143 (Fin.cases bounded144 (Fin.cases bounded145 (Fin.cases bounded146 (Fin.cases bounded147 (Fin.cases bounded148 (fun impossible => Fin.elim0 impossible))))))))))))))))))))))))

private theorem bounded93 : Bounded primes 10 4423 domain93 := by
  apply bounded_cut (cut := 10862)
  · have checked : domain93.all (fun n => decide (n ≤ 10862 ∨ 10862+10 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded94
  · exact bounded149

private theorem bounded28 : Bounded primes 10 4423 domain28 := by
  exact bounded_residues (p := 41) (by decide +kernel) (Fin.cases bounded29 (Fin.cases bounded30 (Fin.cases bounded31 (Fin.cases bounded32 (Fin.cases bounded33 (Fin.cases bounded34 (Fin.cases bounded35 (Fin.cases bounded36 (Fin.cases bounded37 (Fin.cases bounded38 (Fin.cases bounded39 (Fin.cases bounded40 (Fin.cases bounded41 (Fin.cases bounded42 (Fin.cases bounded43 (Fin.cases bounded44 (Fin.cases bounded45 (Fin.cases bounded46 (Fin.cases bounded47 (Fin.cases bounded48 (Fin.cases bounded49 (Fin.cases bounded50 (Fin.cases bounded51 (Fin.cases bounded52 (Fin.cases bounded53 (Fin.cases bounded54 (Fin.cases bounded55 (Fin.cases bounded56 (Fin.cases bounded57 (Fin.cases bounded58 (Fin.cases bounded59 (Fin.cases bounded60 (Fin.cases bounded61 (Fin.cases bounded62 (Fin.cases bounded63 (Fin.cases bounded64 (Fin.cases bounded65 (Fin.cases bounded66 (Fin.cases bounded67 (Fin.cases bounded68 (Fin.cases bounded69 (fun impossible => Fin.elim0 impossible))))))))))))))))))))))))))))))))))))))))))

private theorem bounded27 : Bounded primes 10 4423 domain27 := by
  apply bounded_cut (cut := 11912)
  · have checked : domain27.all (fun n => decide (n ≤ 11912 ∨ 11912+10 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded28
  · exact bounded70

private theorem bounded22 : Bounded primes 10 4423 domain22 := by
  exact bounded_residues (p := 23) (by decide +kernel) (Fin.cases bounded23 (Fin.cases bounded24 (Fin.cases bounded25 (Fin.cases bounded26 (Fin.cases bounded27 (Fin.cases bounded71 (Fin.cases bounded72 (Fin.cases bounded73 (Fin.cases bounded74 (Fin.cases bounded75 (Fin.cases bounded76 (Fin.cases bounded77 (Fin.cases bounded78 (Fin.cases bounded79 (Fin.cases bounded80 (Fin.cases bounded81 (Fin.cases bounded82 (Fin.cases bounded83 (Fin.cases bounded84 (Fin.cases bounded85 (Fin.cases bounded86 (Fin.cases bounded87 (Fin.cases bounded88 (fun impossible => Fin.elim0 impossible))))))))))))))))))))))))

private theorem bounded21 : Bounded primes 10 4423 domain21 := by
  apply bounded_cut (cut := 12017)
  · have checked : domain21.all (fun n => decide (n ≤ 12017 ∨ 12017+10 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded22
  · exact bounded89

private theorem bounded19 : Bounded primes 10 4423 domain19 := by
  apply bounded_cut (cut := 6602)
  · have checked : domain19.all (fun n => decide (n ≤ 6602 ∨ 6602+10 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded20
  · exact bounded21

private theorem bounded4 : Bounded primes 10 4423 domain4 := by
  exact bounded_residues (p := 19) (by decide +kernel) (Fin.cases bounded5 (Fin.cases bounded6 (Fin.cases bounded7 (Fin.cases bounded8 (Fin.cases bounded9 (Fin.cases bounded10 (Fin.cases bounded11 (Fin.cases bounded12 (Fin.cases bounded13 (Fin.cases bounded14 (Fin.cases bounded15 (Fin.cases bounded16 (Fin.cases bounded17 (Fin.cases bounded18 (Fin.cases bounded19 (Fin.cases bounded90 (Fin.cases bounded91 (Fin.cases bounded92 (Fin.cases bounded93 (fun impossible => Fin.elim0 impossible))))))))))))))))))))

private theorem bounded2 : Bounded primes 10 4423 domain2 := by
  apply bounded_cut (cut := 4622)
  · have checked : domain2.all (fun n => decide (n ≤ 4622 ∨ 4622+10 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded3
  · exact bounded4

private theorem bounded1 : Bounded primes 10 4423 domain1 := by
  exact bounded_residues (p := 17) (by decide +kernel) (Fin.cases bounded2 (Fin.cases bounded150 (Fin.cases bounded174 (Fin.cases bounded310 (Fin.cases bounded334 (Fin.cases bounded482 (Fin.cases bounded483 (Fin.cases bounded484 (Fin.cases bounded560 (Fin.cases bounded561 (Fin.cases bounded956 (Fin.cases bounded957 (Fin.cases bounded958 (Fin.cases bounded1353 (Fin.cases bounded1354 (Fin.cases bounded1430 (Fin.cases bounded1431 (fun impossible => Fin.elim0 impossible))))))))))))))))))

private theorem bounded0 : Bounded primes 10 4423 domain0 := by
  apply bounded_cut (cut := 12227)
  · have checked : domain0.all (fun n => decide (n ≤ 12227 ∨ 12227+10 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded1
  · exact bounded1432

theorem upper_in_normalized_period : Bounded primes 10 4423 support :=
  bounded0

private def tail : List Nat := [1,3,13,16,21,25,31,34,43,51,58,63,64,66,69,70,73,78,84,85,91,99,108,114,120,121,126,136,139,144,151,153,154,163,165,174,183,186,189,190,199,205,211,213,216,225,228,231,234,235,244,246,253,255,258,265,273,276,280,289,295,298,304,310,318,319,324,328,330,331,339,349,354,360,361,364,370,373,375,384,388,393,394,396,400,409,415,421,423,433,441,450,456,465,466,471,475,480,484,489,498,499,508,513,514,519,525,529,531,541,543,550,559,564,570,571,573,580,588,591,594,595,598,603,610,616,624,630,634,636,643,645,651,658,661,669,675,676,681,690,693,696,703,709,714,724,729,736,738,744,745,751,760,763,766,771,774,780,781,783,786,790,799,804,805,811,816,819,825,826,829,835,840,841,849,850,858,868,871,874,883,888,889,898,900,903,906,913,916,918,921,928,933,934,939,945,954,958,960,966,969,970,973,975,979,984,988,991,1000,1009,1011,1015,1021,1023,1030,1033,1038,1044,1050,1054,1059,1060,1063,1066,1075,1078,1086,1093,1098,1101,1108,1110,1113,1123,1131,1135,1140,1149,1156,1158,1164,1168,1170,1179,1180,1189,1191,1200,1210,1219,1221,1228,1234,1239,1243,1245,1246,1254,1255,1261,1264,1273,1278,1285,1288,1291,1296,1299,1305,1306,1308,1311,1318,1323,1324,1333,1336,1338,1339,1345,1350,1360,1368,1369,1374,1375,1383,1386,1389,1395,1396,1401,1408,1410,1411,1420,1429,1431,1434,1435,1438,1444,1446,1449,1450,1455,1464,1465,1470,1476,1479,1485,1486,1488,1495,1498,1500,1501,1506,1515,1516,1521,1530,1533,1539,1540,1548,1554,1555,1560,1563,1564,1569,1578,1581,1585,1593,1599,1600,1603,1605,1606,1611,1621,1624,1633,1635,1639,1644,1654,1659,1663,1668,1675,1683,1686,1695,1696,1701,1704,1710,1714,1719,1725,1726,1729,1738,1743,1749,1753,1756,1759,1768,1771,1774,1780,1785,1786,1789,1791,1798,1800,1806,1815,1816,1819,1828,1831,1833,1836,1840,1849,1858,1866,1875,1878,1884,1890,1891,1893,1894,1899,1903,1905,1914,1918,1921,1929,1933,1935,1941,1950,1956,1960,1963,1969,1971,1981,1984,1990,1999,2001,2005,2013,2016,2023,2026,2029,2038,2040,2044,2046,2055,2059,2061,2064,2065,2071,2073,2079,2089,2094,2100,2101,2106,2113,2116,2124,2131,2139,2143,2146,2155,2163,2169,2176,2179,2181,2185,2190,2193,2194,2200,2205,2208,2211,2214,2215,2223,2226,2229,2230,2235,2244,2248,2253,2256,2263,2265,2269,2274,2275,2284,2293,2296,2304,2311,2319,2328,2331,2341,2346,2353,2361,2370,2380,2383,2386,2388,2389,2398,2403,2409,2416,2418,2428,2436,2440,2443,2445,2454,2463,2473,2479,2484,2491,2496,2499,2500,2508,2509,2515,2523,2526,2529,2530,2533,2538,2545,2548,2551,2559,2565,2566,2571,2575,2583,2590,2593,2596,2598,2608,2611,2614,2619,2626,2631,2638,2640,2643,2650,2653,2656,2659,2664,2671,2674,2676,2685,2688,2691,2695,2698,2704,2709,2716,2718,2725,2730,2733,2736,2739,2740,2743,2746,2751,2761,2766,2773,2775,2776,2781,2790,2796,2803,2809,2814,2815,2818,2820,2824,2830,2838,2841,2845,2853,2859,2860,2863,2871,2874,2883,2893,2898,2904,2911,2920,2923,2925,2926,2934,2944,2946,2950,2955,2958,2961,2964,2974,2983,2985,2988,2989,2991,2995,3004,3010,3013,3021,3025,3030,3034,3039,3045,3048,3051,3060,3063,3066,3073,3079,3081,3084,3094,3103,3111,3121,3124,3129,3136,3145,3150,3154,3160,3165,3168,3178,3180,3181,3189,3193,3195,3198,3199,3205,3210,3220,3223,3231,3234,3235,3244,3249,3255,3256,3259,3264,3270,3271,3279,3283,3286,3289,3294,3300,3310,3313,3318,3319,3321,3325,3331,3333,3336,3340,3346,3348,3355,3363,3364,3366,3370,3373,3375,3376,3378,3381,3384,3390,3396,3403,3406,3409,3415,3424,3429,3430,3439,3441,3448,3450,3451,3454,3459,3465,3466,3469,3474,3478,3481,3489,3490,3495,3501,3508,3510,3514,3523,3528,3535,3541,3543,3546,3549,3550,3556,3565,3574,3580,3583,3586,3588,3594,3595,3600,3601,3604,3606,3609,3613,3618,3628,3633,3640,3643,3648,3651,3654,3660,3661,3663,3664,3670,3675,3676,3679,3688,3693,3696,3705,3706,3709,3711,3714,3718,3721,3723,3726,3730,3739,3744,3754,3763,3766,3774,3780,3781,3783,3786,3789,3795,3796,3804,3810,3816,3825,3829,3835,3840,3846,3849,3858,3859,3861,3864,3865,3873,3879,3880,3886,3888,3891,3894,3898,3906,3909,3919,3924,3934,3936,3940,3948,3951,3961,3964,3970,3973,3975,3976,3979,3985,3990,3996,4000,4008,4011,4020,4024,4033,4038,4041,4048,4053,4060,4063,4068,4075,4078,4080,4090,4095,4099,4101,4105,4111,4116,4119,4129,4134,4138,4143,4144,4146,4155,4161,4165,4168,4174,4179,4183,4185,4194,4195,4203,4204,4209,4213,4221,4224,4228,4231,4234,4236,4246,4248,4251,4260,4264,4269,4270,4276,4281,4290,4291,4293,4294,4299,4300,4306,4308,4309,4314,4315,4320,4326,4333,4336,4341,4350,4353,4354,4360,4365,4375,4378,4381,4389,4393,4398,4399,4404,4413,4419,4423]
private def omitted : List Nat := [0,0,0,2,0,2,0,5,0,2,0,6,0,2,0,2,0,11,0,17,0,2,0,10,0,2,0,2,0,24,0,26,0,2,0,2,0,19,0,2,0,18,0,4,0,2,0,15,0,5,0,2,0,28,0,2,0,2,0,50,0,40,0,2,0,2,0,9,0,2,0,8,0,49,0,2,0,5,0,56,0,2,0,30,0,2,0,2,0,29,0,2,0,2,0,2,0,67,0,2,0,77,0,32,0,2,0,93,0,6,0,2,0,74,0,2,0,2,0,5,0,6,0,2,0,2,0,93,0,2,0,93,0,5,0,2,0,129,0,101,0,2,0,2,0,2,0,2,0,46,0,146,0,2,0,2,0,137,0,2,0,5,0,94,0,2,0,117,0,2,0,2,0,39,0,2,0,2,0,112,0,19,0,2,0,2,0,6,0,2,0,48,0,123,0,2,0,88,0,168,0,2,0,5,0,2,0,2,0,6,0,197,0,2,0,2,0,5,0,2,0,2,0,175,0,2,0,95,0,20,0,2,0,60,0,2,0,2,0,68,0,238,0,2,0,2,0,2,0,2,0,125,0,6,0,2,0,46,0,5,0,2,0,168,0,2,0,2,0,39,0,50,0,2,0,2,0,29,0,2,0,191,0,175,0,2,0,5,0,11,0,2,0,15,0,2,0,2,0,2,0,4,0,2,0,2,0,178,0,2,0,96,0,95,0,2,0,52,0,6,0,2,0,11,0,2,0,2,0,5,0,32,0,2,0,2,0,28,0,2,0,6,0,5,0,2,0,59,0,77,0,2,0,48,0,2,0,2,0,44,0,17,0,2,0,2,0,76,0,2,0,5,0,22,0,2,0,2,0,29,0,2,0,36,0,2,0,2,0,6,0,10,0,2,0,2,0,42,0,2,0,5,0,2,0,2,0,6,0,2,0,2,0,5,0,2,0,2,0,8,0,9,0,2,0,2,0,5,0,2,0,20,0,15,0,2,0,2,0,46,0,2,0,52,0,2,0,2,0,6,0,6,0,2,0,2,0,10,0,2,0,2,0,9,0,2,0,15,0,5,0,2,0,4,0,2,0,2,0,6,0,2,0,2,0,2,0,7,0,2,0,10,0,10,0,2,0,5,0,6,0,2,0,19,0,2,0,2,0,7,0,5,0,2,0,2,0,6,0,2,0,57,0,5,0,2,0,10,0,9,0,2,0,2,0,2,0,2,0,5,0,6,0,2,0,2,0,9,0,2,0,9,0,5,0,2,0,8,0,2,0,2,0,2,0,2,0,2,0,5,0,10,0,2,0,2,0,5,0,2,0,5,0,6,0,2,0,12,0,8,0,2,0,15,0,2,0,2,0,5,0,4,0,2,0,2,0,24,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,8,0,9,0,2,0,7,0,5,0,2,0,9,0,2,0,2,0,8,0,36,0,2,0,2,0,7,0,2,0,2,0,9,0,2,0,2,0,5,0,2,0,5,0,2,0,2,0,2,0,8,0,2,0,2,0,11,0,2,0,4,0,9,0,2,0,5,0,7,0,2,0,2,0,2,0,2,0,2,0,5,0,2,0,2,0,6,0,2,0,4,0,7,0,2,0,6,0,4,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,2,0,5,0,2,0,6,0,2,0,2,0,2,0,6,0,2,0,4,0,2,0,2,0,10,0,6,0,2,0,2,0,8,0,2,0,2,0,2,0,2,0,4,0,4,0,2,0,4,0,2,0,2,0,4,0,4,0,2,0,2,0,4,0,2,0,7,0,5,0,2,0,4,0,7,0,2,0,5,0,2,0,2,0,4,0,5,0,2,0,2,0,5,0,2,0,4,0,2,0,2,0,7,0,2,0,2,0,6,0,2,0,2,0,6,0,2,0,2,0,2,0,10,0,2,0,5,0,12,0,2,0,4,0,5,0,2,0,4,0,2,0,2,0,6,0,7,0,2,0,2,0,7,0,2,0,8,0,6,0,2,0,5,0,5,0,2,0,2,0,2,0,2,0,6,0,5,0,2,0,2,0,5,0,2,0,5,0,6,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,5,0,5,0,2,0,4,0,4,0,2,0,7,0,2,0,2,0,4,0,4,0,2,0,2,0,6,0,2,0,2,0,2,0,2,0,6,0,4,0,2,0,4,0,2,0,2,0,5,0,5,0,2,0,2,0,2,0,2,0,4,0,8,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,2,0,4,0,2,0,8,0,2,0,2,0,6,0,2,0,2,0,6,0,2,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,4,0,2,0,2,0,2,0,4,0,2,0,6,0,2,0,2,0,2,0,5,0,2,0,2,0,2,0,2,0,4,0,5,0,2,0,5,0,4,0,2,0,5,0,2,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,5,0,2,0,2,0,2,0,2,0,5,0,4,0,2,0,5,0,2,0,2,0,2,0,2,0,2,0,2,0,5,0,2,0,2,0,5,0,2,0,5,0,8,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,6,0,4,0,2,0,4,0,4,0,2,0,5,0,2,0,2,0,7,0,2,0,2,0,2,0,2,0,2,0,4,0,4,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,2,0,5,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,6,0,4,0,2,0,2,0,7,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,6,0,2,0,2,0,2,0,4,0,2,0,2,0,5,0,2,0,2,0,2,0,2,0,11,0,7,0,2,0,4,0,2,0,2,0,2,0,6,0,2,0,2,0,5,0,2,0,2,0,5,0,2,0,5,0,4,0,2,0,2,0,2,0,2,0,5,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,14,0,8,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,5,0,2,0,5,0,4,0,2,0,2,0,9,0,2,0,5,0,2,0,2,0,2,0,7,0,2,0,2,0,5,0,2,0,6,0,4,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,4,0,4,0,2,0,2,0,2,0,2,0,2,0,5,0,2,0,2,0,4,0,2,0,4,0,2,0,2,0,6,0,5,0,2,0,2,0,4,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,4,0,2,0,2,0,5,0,4,0,2,0,2,0,7,0,2,0,6,0,5,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,4,0,4,0,2,0,2,0,4,0,2,0,5,0,7,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,8,0,2,0,4,0,2,0,2,0,4,0,4,0,2,0,4,0,2,0,2,0,2,0,6,0,2,0,2,0,5,0,2,0,6,0,5,0,2,0,5,0,4,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,7,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,4,0,5,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,5,0,4,0,2,0,4,0,2,0,2,0,4,0,6,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,4,0,4,0,2,0,4,0,2,0,2,0,8,0,4,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,5,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,6,0,5,0,2,0,2,0,4,0,2,0,5,0,5,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,9,0,2,0,5,0,4,0,2,0,2,0,4,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,5,0,4,0,2,0,4,0,2,0,2,0,4,0,4,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,5,0,4,0,2,0,4,0,2,0,2,0,5,0,4,0,2,0,2,0,2,0,2,0,4,0,4,0,2,0,4,0,4,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,6,0,4,0,2,0,4,0,2,0,2,0,7,0,5,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,4,0,4,0,2,0,2,0,2,0,2,0,4,0,4,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,4,0,4,0,2,0,2,0,4,0,2,0,4,0,2,0,2,0,2,0,4,0,2,0,4,0,2,0,2,0,5,0,5,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,5,0,4,0,2,0,4,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,5,0,4,0,2,0,2,0,4,0,2,0,4,0,2,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,5,0,4,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,5,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,4,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,4,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,6,0,4,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,4,0,2,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,4,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,6,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,5,0,4,0,2,0,5,0,4,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,4,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,5,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,4,0,2,0,5,0,4,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,4,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,4,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,5,0,4,0,2,0,4,0,2,0,2,0,5,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,6,0,4,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,5,0,4,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,5,0,4,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,2,0,4,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,6,0,4,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,5,0,4,0,2,0,2,0,2,0,2,0,5,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,5,0,4,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,5,0,4,0,2,0,4,0,2,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,6,0,4,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,5,0,4,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,5,0,4,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,4,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,6,0,4,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,2,0,4,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,4,0,2,0]

theorem attainable : ∃ xs : List Nat, Walk 10 0 xs ∧ 4423 ∈ 0 :: xs ∧ AvoidsOdd (0 :: xs) := by
  refine ⟨tail, walk_of_check (by decide +kernel), by decide +kernel, ?_⟩
  exact avoidsOdd_of_check (d := 4423) (omitted := omitted) (by decide +kernel)

theorem upper {x : Nat} {xs : List Nat} (w : Walk 10 x xs) (adm : Admissible primes (x::xs)) :
    ∀ n ∈ x::xs, n-x ≤ 4423 := by
  obtain ⟨r3, missing3⟩ := adm 3 (by decide +kernel)
  obtain ⟨r5, missing5⟩ := adm 5 (by decide +kernel)
  obtain ⟨r7, missing7⟩ := adm 7 (by decide +kernel)
  obtain ⟨r11, missing11⟩ := adm 11 (by decide +kernel)
  obtain ⟨r13, missing13⟩ := adm 13 (by decide +kernel)
  let translation : Nat := 12227 + 5005*(3-r3.val) + 6006*(5-r5.val) + 10725*(7-r7.val) + 1365*(11-r11.val) + 6930*(13-r13.val)
  have shift3 : (2788+translation)%3 = (3-r3.val)%3 := by
    have eq : 2788+translation = (3-r3.val)+3*(5005 + 1668*(3-r3.val) + 2002*(5-r5.val) + 3575*(7-r7.val) + 455*(11-r11.val) + 2310*(13-r13.val)) := by
      dsimp only [translation]
      omega
    rw [eq, Nat.add_mod] <;> simp
  have shift5 : (2788+translation)%5 = (5-r5.val)%5 := by
    have eq : 2788+translation = (5-r5.val)+5*(3003 + 1001*(3-r3.val) + 1201*(5-r5.val) + 2145*(7-r7.val) + 273*(11-r11.val) + 1386*(13-r13.val)) := by
      dsimp only [translation]
      omega
    rw [eq, Nat.add_mod] <;> simp
  have shift7 : (2788+translation)%7 = (7-r7.val)%7 := by
    have eq : 2788+translation = (7-r7.val)+7*(2145 + 715*(3-r3.val) + 858*(5-r5.val) + 1532*(7-r7.val) + 195*(11-r11.val) + 990*(13-r13.val)) := by
      dsimp only [translation]
      omega
    rw [eq, Nat.add_mod] <;> simp
  have shift11 : (2788+translation)%11 = (11-r11.val)%11 := by
    have eq : 2788+translation = (11-r11.val)+11*(1365 + 455*(3-r3.val) + 546*(5-r5.val) + 975*(7-r7.val) + 124*(11-r11.val) + 630*(13-r13.val)) := by
      dsimp only [translation]
      omega
    rw [eq, Nat.add_mod] <;> simp
  have shift13 : (2788+translation)%13 = (13-r13.val)%13 := by
    have eq : 2788+translation = (13-r13.val)+13*(1155 + 385*(3-r3.val) + 462*(5-r5.val) + 825*(7-r7.val) + 105*(11-r11.val) + 533*(13-r13.val)) := by
      dsimp only [translation]
      omega
    rw [eq, Nat.add_mod] <;> simp
  apply bounded_rotated upper_in_normalized_period w adm translation (origin := 2788) (period := 15015)
  · intro n hn
    apply List.mem_filter.mpr
    refine ⟨List.mem_map.mpr ⟨_, List.mem_range.mpr (Nat.mod_lt _ (by decide)), rfl⟩, ?_⟩
    apply List.all_eq_true.mpr
    intro p hp
    simp [wheel] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact bne_iff_ne.mpr (wheel_residue (by decide) shift3 r3.isLt (missing3 n hn))
    · exact bne_iff_ne.mpr (wheel_residue (by decide) shift5 r5.isLt (missing5 n hn))
    · exact bne_iff_ne.mpr (wheel_residue (by decide) shift7 r7.isLt (missing7 n hn))
    · exact bne_iff_ne.mpr (wheel_residue (by decide) shift11 r11.isLt (missing11 n hn))
    · exact bne_iff_ne.mpr (wheel_residue (by decide) shift13 r13.isLt (missing13 n hn))
  · have checkBarrier : support.all (fun n => decide (n+10 < 2788+15015)) = true := by decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checkBarrier n hn)

#print axioms upper

#print axioms upper_in_normalized_period
#print axioms attainable

end Fleet687.Component.Case10
