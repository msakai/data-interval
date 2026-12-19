{-# OPTIONS_GHC -Wall -fno-warn-orphans #-}
{-# LANGUAGE CPP, LambdaCase, ScopedTypeVariables #-}
{-# LANGUAGE Safe #-}
{-# LANGUAGE RoleAnnotations #-}
-- |
-- Module      :  Data.RealFloatInterval
-- Copyright   :  (c) Masahiro Sakai 2011-2013, Andrew Lelechenko 2020
-- License     :  BSD-style
--
-- Maintainer  :  masahiro.sakai@gmail.com
-- Stability   :  provisional
-- Portability :  non-portable (CPP, ScopedTypeVariables, DeriveDataTypeable)
--
-- @since 2.1.3
module Data.RealFloatInterval
  (
  -- * Interval type
    Interval
  , Boundary(..)

  -- * Construction
  , interval
  , (<=..<=)
  , (<..<=)
  , (<=..<)
  , (<..<)
  , fromUnorderedBounds
  , whole
  , empty
  , singleton

  -- * Query
  , null
  , isSingleton
  , extractSingleton
  , member
  , notMember
  , isSubsetOf
  , isProperSubsetOf
  , isConnected
  , lowerBound
  , upperBound
  , lowerBound'
  , upperBound'
  , width

  -- * Universal comparison operators
  , (<!), (<=!), (==!), (>=!), (>!), (/=!)

  -- * Existential comparison operators
  , (<?), (<=?), (==?), (>=?), (>?), (/=?)

  -- * Existential comparison operators that produce witnesses (experimental)
  , (<??), (<=??), (==??), (>=??), (>??), (/=??)

  -- * Combine
  , intersection
  , intersections
  , hull
  , hulls
  , pointwiseMin
  , pointwiseMax

  -- * Map
  , mapMonotonic

  -- * Operations
  , pickup
  , simplestRationalWithin

  -- * Intervals relation
  , relate

  -- * Operations on the keys of 'Data.Map'
  , restrictMapKeysToInterval
  , withoutMapKeysFromInterval

  -- * Operations on 'Data.Set'
  , intersectionSetAndInterval
  , differenceSetAndInterval
  ) where

import Data.ExtendedReal
import Data.Interval (null, isSingleton, extractSingleton, isSubsetOf, isProperSubsetOf, isConnected, (<!), (<=!), (==!), (>=!), (>!), (/=!), (<?), (<=?), (==?), (>=?), (>?), (/=?), (<??), (<=??), (==??), (>=??), (>??), (/=??), intersection, intersections, hull, hulls, pickup, simplestRationalWithin, relate, restrictMapKeysToInterval, withoutMapKeysFromInterval, intersectionSetAndInterval, differenceSetAndInterval, pointwiseMin, pointwiseMax)
import Data.Interval.Internal (Boundary(..), Interval, empty, singleton)
import qualified Data.Interval.Internal as Internal
import Prelude hiding (null)
import Control.Arrow (first)

infix 5 <=..<=
infix 5 <..<=
infix 5 <=..<
infix 5 <..<

-- | Lower endpoint (/i.e./ greatest lower bound) of the interval,
-- together with 'Boundary' information.
-- The result is convenient to use as an argument for 'interval'.
lowerBound' :: RealFloat r => Interval r -> (r, Boundary)
lowerBound' = first toRealFloat . Internal.lowerBound'

-- | Upper endpoint (/i.e./ least upper bound) of the interval,
-- together with 'Boundary' information.
-- The result is convenient to use as an argument for 'interval'.
upperBound' :: RealFloat r => Interval r -> (r, Boundary)
upperBound' = first toRealFloat . Internal.upperBound'

-- | Lower endpoint (/i.e./ greatest lower bound)  of the interval.
lowerBound :: RealFloat r => Interval r -> r
lowerBound = fst . lowerBound'

-- | Upper endpoint (/i.e./ least upper bound) of the interval.
upperBound :: RealFloat r => Interval r -> r
upperBound = fst . upperBound'

-- | Smart constructor for 'Interval'
interval :: RealFloat r => (r, Boundary) -> (r, Boundary) -> Interval r
interval lb ub = Internal.interval (first fromRealFloat lb) (first fromRealFloat ub)

-- | Same as 'interval' but swaps the lower and upper bounds when given in
-- reverse order.
fromUnorderedBounds :: RealFloat r => (r, Boundary) -> (r, Boundary) -> Interval r
fromUnorderedBounds lb ub = Internal.fromUnorderedBounds (first fromRealFloat lb) (first fromRealFloat ub)

-- | Closed interval [@l@,@u@]
(<=..<=)
  :: (Ord r, RealFloat r)
  => r -- ^ lower bound @l@
  -> r -- ^ upper bound @u@
  -> Interval r
(<=..<=) lb ub = interval (lb, Closed) (ub, Closed)

-- | Left-open right-closed interval (@l@,@u@]
(<..<=)
  :: (Ord r, RealFloat r)
  => r -- ^ lower bound @l@
  -> r -- ^ upper bound @u@
  -> Interval r
(<..<=) lb ub = interval (lb, Open) (ub, Closed)

-- | Left-closed right-open interval [@l@, @u@)
(<=..<)
  :: (Ord r, RealFloat r)
  => r -- ^ lower bound @l@
  -> r -- ^ upper bound @u@
  -> Interval r
(<=..<) lb ub = interval (lb, Closed) (ub, Open)

-- | Open interval (@l@, @u@)
(<..<)
  :: (Ord r, RealFloat r)
  => r -- ^ lower bound @l@
  -> r -- ^ upper bound @u@
  -> Interval r
(<..<) lb ub = interval (lb, Open) (ub, Open)

-- | Whole real number line (-∞, ∞)
whole :: Ord r => Interval r
whole = Internal.interval (NegInf, Open) (PosInf, Open)

-- | Is the element finite and in the interval?
member :: (Ord r, RealFloat r) => r -> Interval r -> Bool
member x i = condLB && condUB
  where
    (x1, in1) = lowerBound' i
    (x2, in2) = upperBound' i
    condLB = case in1 of
      Open   -> x1 <  x
      Closed -> x1 <= x
    condUB = case in2 of
      Open   -> x <  x2
      Closed -> x <= x2

-- | Is the element infinite or not in the interval?
notMember :: (Ord r, RealFloat r) => r -> Interval r -> Bool
notMember a i = not $ member a i

-- | Width of a interval. Width of an unbounded interval is infinite.
width :: (Num r, Ord r, RealFloat r) => Interval r -> r
width x
  | null x = 0
  | otherwise = fst (upperBound' x) - fst (lowerBound' x)

-- | @mapMonotonic f i@ is the image of @i@ under @f@, where @f@ must be a strict monotone function,
-- preserving negative and positive infinities.
mapMonotonic :: (Ord a, Ord b, RealFloat a, RealFloat b) => (a -> b) -> Interval a -> Interval b
mapMonotonic f i = Internal.interval (applyF lb, in1) (applyF ub, in2)
  where
    (lb, in1) = Internal.lowerBound' i
    (ub, in2) = Internal.upperBound' i
    applyF = \case
      PosInf -> PosInf
      NegInf -> NegInf
      Finite r -> fromRealFloat $ f r
