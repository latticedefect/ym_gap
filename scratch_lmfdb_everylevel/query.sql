-- LMFDB (read-only mirror, through the LMFDB MCP, 2026-11-23). The open every-level statements of
-- YMGap/IcosianEveryLevel.lean against the weight-2 newspaces of trivial character at every prime level q > 7.
-- n = dim S_2(Gamma_0(q)) + 1 (the Brandt module is M_2(Gamma_0(q))); tr B_2 = 3 + tr T_2 on S_2;
-- T_2^2 = T_4 + 2 gives tr B_2^2 = 7 + tr T_4 + 2n, so icoTrace = tr B_2^2 - 4n = 7 + tr T_4 - 2n.
-- Coins (jacobiSym D q, q an odd prime): chi_-4 by q mod 4, chi_-3 by q mod 3, chi_-8 by q mod 8,
-- chi_-7(q) = (q/7), chi_-15 = chi_-3 * (q/5).
-- Weil, a necessary test from traces: sum over newforms of a_2^8 = T(256) + 14 T(64) + 80 T(16) + 224 T(4) + 224 g
-- (from a_{2^{j+1}} = a_2 a_{2^j} - 2 a_{2^{j-1}}), at most g (2 sqrt 2)^8 = 4096 g if every |a_2| <= 2 sqrt 2.
WITH s AS (
 SELECT level AS q, dim AS g,
   COALESCE(traces[2],0) AS t2, COALESCE(traces[4],0) AS t4, COALESCE(traces[16],0) AS t16,
   COALESCE(traces[64],0) AS t64, COALESCE(traces[256],0) AS t256,
   CASE WHEN level % 4 = 1 THEN 1 ELSE -1 END AS c4,
   CASE WHEN level % 3 = 1 THEN 1 ELSE -1 END AS c3,
   CASE WHEN level % 8 IN (1,3) THEN 1 ELSE -1 END AS c8,
   CASE WHEN level % 7 IN (1,2,4) THEN 1 ELSE -1 END AS c7,
   CASE WHEN level % 5 IN (1,4) THEN 1 ELSE -1 END AS c5
 FROM mf_newspaces WHERE weight = 2 AND char_orbit_index = 1 AND level_is_prime AND level > 7)
SELECT COUNT(*) AS levels, MIN(q) AS qmin, MAX(q) AS qmax,
 SUM(CASE WHEN 12*(g+1) = (q-1) + 3*(1-c4) + 4*(1-c3) THEN 0 ELSE 1 END) AS mass_fail,
 SUM(CASE WHEN 2*(t2+3) = (1-c4)+(1-c8)+2*(1-c7) THEN 0 ELSE 1 END) AS rung1_fail,
 SUM(CASE WHEN 2*(7+t4-(g+1)) = (1-c4)+2*(1-c3)+2*(1-c7)+4*(1-c3*c5) THEN 0 ELSE 1 END) AS rung2_fail,
 SUM(CASE WHEN t256 + 14*t64 + 80*t16 + 224*t4 + 224*g <= 4096*g THEN 0 ELSE 1 END) AS weil8_fail,
 MAX(CASE WHEN g > 0 THEN power((t256 + 14*t64 + 80*t16 + 224*t4 + 224*g)::float8 / g, 0.125) / (2*sqrt(2)) END) AS weil8_max_ratio,
 MAX(CASE WHEN g > 0 THEN sqrt((t4 + 2*g)::float8 / g) / (2*sqrt(2)) END) AS rms_max_ratio,
 MIN(t2) AS t2min, MAX(t2) AS t2max, MAX(t4) AS t4max
FROM s;

-- The class numbers under shadow_every_level and iwasawa_zero.
SELECT label, degree, disc_abs, class_number, class_group, is_galois, conductor, used_grh FROM nf_fields
 WHERE label IN ('2.2.5.1','4.0.400.1','10.10.762939453125.1');
